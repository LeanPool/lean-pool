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
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P076

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock341.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v02276, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v02292, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v02308, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template0, [
       (EN.Certificate.SharedKeys.v02324, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template0, [
       (EN.Certificate.SharedKeys.v02345, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template1, [
       (EN.Certificate.SharedKeys.v02287, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template2, [
       (EN.Certificate.SharedKeys.v04642, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template1, [
       (EN.Certificate.SharedKeys.v02303, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template2, [
       (EN.Certificate.SharedKeys.v04647, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template1, [
       (EN.Certificate.SharedKeys.v02319, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template2, [
       (EN.Certificate.SharedKeys.v04652, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template2, [
       (EN.Certificate.SharedKeys.v04652, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template1, [
       (EN.Certificate.SharedKeys.v02339, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template2, [
       (EN.Certificate.SharedKeys.v04658, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template1, [
       (EN.Certificate.SharedKeys.v02356, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template2, [
       (EN.Certificate.SharedKeys.v04664, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template3, [
       (EN.Certificate.SharedKeys.v02283, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), mark0, mark23, template4, [
       (EN.Certificate.SharedKeys.v05884, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), mark0, mark24, template3, [
       (EN.Certificate.SharedKeys.v02298, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template4, [
       (EN.Certificate.SharedKeys.v05888, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template3, [
       (EN.Certificate.SharedKeys.v02315, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template4, [
       (EN.Certificate.SharedKeys.v05895, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template3, [
       (EN.Certificate.SharedKeys.v02334, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template4, [
       (EN.Certificate.SharedKeys.v05888, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), mark0, mark34, template4, [
       (EN.Certificate.SharedKeys.v05895, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template3, [
       (EN.Certificate.SharedKeys.v02352, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template4, [
       (EN.Certificate.SharedKeys.v05901, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template5, [
       (EN.Certificate.SharedKeys.v06811, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template5, [
       (EN.Certificate.SharedKeys.v06817, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template5, [
       (EN.Certificate.SharedKeys.v06830, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template5, [
       (EN.Certificate.SharedKeys.v06824, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template5, [
       (EN.Certificate.SharedKeys.v06836, maskMove21)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template5, [
      (EN.Certificate.SharedKeys.v06843, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template5, [
       (EN.Certificate.SharedKeys.v06849, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template6, [
       (EN.Certificate.SharedKeys.v02279, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template7, [
       (EN.Certificate.SharedKeys.v05905, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template6, [
       (EN.Certificate.SharedKeys.v02298, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template7, [
       (EN.Certificate.SharedKeys.v05888, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template6, [
       (EN.Certificate.SharedKeys.v02295, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template7, [
       (EN.Certificate.SharedKeys.v05912, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template6, [
       (EN.Certificate.SharedKeys.v02311, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template7, [
       (EN.Certificate.SharedKeys.v05918, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template6, [
       (EN.Certificate.SharedKeys.v02330, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template7, [
       (EN.Certificate.SharedKeys.v05925, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template6, [
       (EN.Certificate.SharedKeys.v02327, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template7, [
       (EN.Certificate.SharedKeys.v05941, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template6, [
       (EN.Certificate.SharedKeys.v02348, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template7, [
       (EN.Certificate.SharedKeys.v05930, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template7, [
       (EN.Certificate.SharedKeys.v05934, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template8, [
       (EN.Certificate.SharedKeys.v06855, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template8, [
       (EN.Certificate.SharedKeys.v06817, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template8, [
       (EN.Certificate.SharedKeys.v06862, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template8, [
       (EN.Certificate.SharedKeys.v06875, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template8, [
       (EN.Certificate.SharedKeys.v06868, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template8, [
       (EN.Certificate.SharedKeys.v06882, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template8, [
       (EN.Certificate.SharedKeys.v06903, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template8, [
       (EN.Certificate.SharedKeys.v06889, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template8, [
       (EN.Certificate.SharedKeys.v06896, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template9, [
       (EN.Certificate.SharedKeys.v08908, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template9, [
       (EN.Certificate.SharedKeys.v08915, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template9, [
       (EN.Certificate.SharedKeys.v08921, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template9, [
       (EN.Certificate.SharedKeys.v08928, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template9, [
       (EN.Certificate.SharedKeys.v08935, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template9, [
       (EN.Certificate.SharedKeys.v08942, maskMove29)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template9, [
      (EN.Certificate.SharedKeys.v08949, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template9, [
       (EN.Certificate.SharedKeys.v08956, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), mark0, mark78, template9, [
       (EN.Certificate.SharedKeys.v08963, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template10, [
       (EN.Certificate.SharedKeys.v09358, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template10, [
       (EN.Certificate.SharedKeys.v09364, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template10, [
       (EN.Certificate.SharedKeys.v09369, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template10, [
       (EN.Certificate.SharedKeys.v09376, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template10, [
       (EN.Certificate.SharedKeys.v09369, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), mark0, mark84, template10, [
       (EN.Certificate.SharedKeys.v09382, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template10, [
       (EN.Certificate.SharedKeys.v09388, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template10, [
       (EN.Certificate.SharedKeys.v09388, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), mark0, mark87, template10, [
       (EN.Certificate.SharedKeys.v09395, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template10, [
       (EN.Certificate.SharedKeys.v09395, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), mark0, mark132, template11, [
       (EN.Certificate.SharedKeys.v08970, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template11, [
       (EN.Certificate.SharedKeys.v08921, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), mark0, mark135, template11, [
       (EN.Certificate.SharedKeys.v08976, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template11, [
       (EN.Certificate.SharedKeys.v08988, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), mark0, mark138, template11, [
       (EN.Certificate.SharedKeys.v08982, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template11, [
       (EN.Certificate.SharedKeys.v08995, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 141), mark0, mark141, template12, [
       (EN.Certificate.SharedKeys.v09402, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template12, [
       (EN.Certificate.SharedKeys.v09369, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), mark0, mark144, template12, [
       (EN.Certificate.SharedKeys.v09413, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template12, [
       (EN.Certificate.SharedKeys.v09408, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template12, [
       (EN.Certificate.SharedKeys.v09425, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), mark0, mark148, template12, [
       (EN.Certificate.SharedKeys.v09419, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template12, [
       (EN.Certificate.SharedKeys.v09432, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 151), mark0, mark151, template13, [
       (EN.Certificate.SharedKeys.v12137, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), mark0, mark152, template13, [
       (EN.Certificate.SharedKeys.v12143, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), mark0, mark154, template13, [
       (EN.Certificate.SharedKeys.v12149, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), mark0, mark155, template13, [
       (EN.Certificate.SharedKeys.v12155, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 157), mark0, mark157, template13, [
       (EN.Certificate.SharedKeys.v12162, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 158), mark0, mark158, template13, [
       (EN.Certificate.SharedKeys.v12168, maskMove53)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 159), mark0, mark159, template13, [
      (EN.Certificate.SharedKeys.v12174, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), mark0, mark161, template14, [
       (EN.Certificate.SharedKeys.v12235, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), mark0, mark162, template14, [
       (EN.Certificate.SharedKeys.v12240, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), mark0, mark164, template14, [
       (EN.Certificate.SharedKeys.v12245, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), mark0, mark165, template14, [
       (EN.Certificate.SharedKeys.v12240, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), mark0, mark166, template14, [
       (EN.Certificate.SharedKeys.v12250, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), mark0, mark168, template14, [
       (EN.Certificate.SharedKeys.v12250, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), mark0, mark169, template14, [
       (EN.Certificate.SharedKeys.v12256, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), mark0, mark170, template14, [
       (EN.Certificate.SharedKeys.v12256, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), mark0, mark172, template15, [
       (EN.Certificate.SharedKeys.v02277, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), mark0, mark173, template16, [
       (EN.Certificate.SharedKeys.v11982, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), mark0, mark174, template15, [
       (EN.Certificate.SharedKeys.v02293, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 175), mark0, mark175, template16, [
       (EN.Certificate.SharedKeys.v11988, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), mark0, mark178, template15, [
       (EN.Certificate.SharedKeys.v02309, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), mark0, mark179, template16, [
       (EN.Certificate.SharedKeys.v11953, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), mark0, mark180, template15, [
       (EN.Certificate.SharedKeys.v02325, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), mark0, mark181, template16, [
       (EN.Certificate.SharedKeys.v11994, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), mark0, mark184, template15, [
       (EN.Certificate.SharedKeys.v02346, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 185), mark0, mark185, template16, [
       (EN.Certificate.SharedKeys.v12001, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), mark0, mark186, template16, [
       (EN.Certificate.SharedKeys.v11970, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 187), mark0, mark187, template17, [
       (EN.Certificate.SharedKeys.v12471, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), mark0, mark188, template17, [
       (EN.Certificate.SharedKeys.v12476, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), mark0, mark190, template17, [
       (EN.Certificate.SharedKeys.v12450, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), mark0, mark191, template17, [
       (EN.Certificate.SharedKeys.v12450, maskMove80)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), mark0, mark192, template17, [
       (EN.Certificate.SharedKeys.v12486, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), mark0, mark194, template17, [
       (EN.Certificate.SharedKeys.v12492, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), mark0, mark195, template17, [
       (EN.Certificate.SharedKeys.v12481, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), mark0, mark196, template18, [
       (EN.Certificate.SharedKeys.v13030, maskMove91)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), mark0, mark197, template18, [
       (EN.Certificate.SharedKeys.v13034, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), mark0, mark199, template18, [
       (EN.Certificate.SharedKeys.v13041, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), mark0, mark200, template18, [
       (EN.Certificate.SharedKeys.v13034, maskMove91)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), mark0, mark202, template18, [
       (EN.Certificate.SharedKeys.v13041, maskMove91)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 203), mark0, mark203, template18, [
      (EN.Certificate.SharedKeys.v13051, maskMove91)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), mark0, mark204, template18, [
       (EN.Certificate.SharedKeys.v13047, maskMove91)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), mark0, mark205, template19, [
       (EN.Certificate.SharedKeys.v13189, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), mark0, mark206, template19, [
       (EN.Certificate.SharedKeys.v13195, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), mark0, mark208, template19, [
       (EN.Certificate.SharedKeys.v13202, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), mark0, mark209, template19, [
       (EN.Certificate.SharedKeys.v13145, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), mark0, mark210, template19, [
       (EN.Certificate.SharedKeys.v13220, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), mark0, mark212, template19, [
       (EN.Certificate.SharedKeys.v13208, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), mark0, mark213, template19, [
       (EN.Certificate.SharedKeys.v13227, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), mark0, mark214, template19, [
       (EN.Certificate.SharedKeys.v13214, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), mark0, mark215, template20, [
       (EN.Certificate.SharedKeys.v13055, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), mark0, mark216, template20, [
       (EN.Certificate.SharedKeys.v13034, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), mark0, mark217, template20, [
       (EN.Certificate.SharedKeys.v13062, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), mark0, mark218, template20, [
       (EN.Certificate.SharedKeys.v13068, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), mark0, mark219, template20, [
       (EN.Certificate.SharedKeys.v13089, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), mark0, mark220, template20, [
       (EN.Certificate.SharedKeys.v13098, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), mark0, mark221, template20, [
       (EN.Certificate.SharedKeys.v13094, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), mark0, mark222, template20, [
       (EN.Certificate.SharedKeys.v13075, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), mark0, mark223, template20, [
       (EN.Certificate.SharedKeys.v13082, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), mark0, mark224, template21, [
       (EN.Certificate.SharedKeys.v13233, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), mark0, mark225, template21, [
       (EN.Certificate.SharedKeys.v13195, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), mark0, mark226, template21, [
       (EN.Certificate.SharedKeys.v13240, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 227), mark0, mark227, template21, [
       (EN.Certificate.SharedKeys.v13246, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 228), mark0, mark228, template21, [
       (EN.Certificate.SharedKeys.v13151, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 229), mark0, mark229, template21, [
       (EN.Certificate.SharedKeys.v13267, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 230), mark0, mark230, template21, [
       (EN.Certificate.SharedKeys.v13281, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 231), mark0, mark231, template21, [
       (EN.Certificate.SharedKeys.v13274, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 232), mark0, mark232, template21, [
       (EN.Certificate.SharedKeys.v13253, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 233), mark0, mark233, template21, [
       (EN.Certificate.SharedKeys.v13260, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 234), mark0, mark234, template22, [
       (EN.Certificate.SharedKeys.v13826, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 235), mark0, mark235, template22, [
       (EN.Certificate.SharedKeys.v13833, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 236), mark0, mark236, template22, [
       (EN.Certificate.SharedKeys.v13839, maskMove100)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 237), mark0, mark237, template22, [
      (EN.Certificate.SharedKeys.v13846, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), mark0, mark238, template22, [
       (EN.Certificate.SharedKeys.v13874, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), mark0, mark239, template22, [
       (EN.Certificate.SharedKeys.v13881, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 240), mark0, mark240, template22, [
       (EN.Certificate.SharedKeys.v13853, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 241), mark0, mark241, template22, [
       (EN.Certificate.SharedKeys.v13888, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 242), mark0, mark242, template22, [
       (EN.Certificate.SharedKeys.v13860, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), mark0, mark243, template22, [
       (EN.Certificate.SharedKeys.v13867, maskMove100)]⟩,
     ⟨(blockIndex 0), (blockIndex 244), mark0, mark244, template23, [
       (EN.Certificate.SharedKeys.v14102, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 245), mark0, mark245, template23, [
       (EN.Certificate.SharedKeys.v14109, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 246), mark0, mark246, template23, [
       (EN.Certificate.SharedKeys.v14115, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 247), mark0, mark247, template23, [
       (EN.Certificate.SharedKeys.v14122, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 248), mark0, mark248, template23, [
       (EN.Certificate.SharedKeys.v14057, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 249), mark0, mark249, template23, [
       (EN.Certificate.SharedKeys.v14150, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 250), mark0, mark250, template23, [
       (EN.Certificate.SharedKeys.v14157, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 251), mark0, mark251, template23, [
       (EN.Certificate.SharedKeys.v14129, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 252), mark0, mark252, template23, [
       (EN.Certificate.SharedKeys.v14164, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 253), mark0, mark253, template23, [
       (EN.Certificate.SharedKeys.v14136, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 254), mark0, mark254, template23, [
       (EN.Certificate.SharedKeys.v14143, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), mark0, mark295, template24, [
       (EN.Certificate.SharedKeys.v13895, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), mark0, mark296, template24, [
       (EN.Certificate.SharedKeys.v13839, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), mark0, mark298, template24, [
       (EN.Certificate.SharedKeys.v13901, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), mark0, mark299, template24, [
       (EN.Certificate.SharedKeys.v13926, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), mark0, mark301, template24, [
       (EN.Certificate.SharedKeys.v13920, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 302), mark0, mark302, template24, [
       (EN.Certificate.SharedKeys.v13907, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 304), mark0, mark304, template24, [
       (EN.Certificate.SharedKeys.v13914, maskMove114)]⟩,
     ⟨(blockIndex 0), (blockIndex 305), mark0, mark305, template25, [
       (EN.Certificate.SharedKeys.v14171, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 306), mark0, mark306, template25, [
       (EN.Certificate.SharedKeys.v14115, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 308), mark0, mark308, template25, [
       (EN.Certificate.SharedKeys.v14177, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 309), mark0, mark309, template25, [
       (EN.Certificate.SharedKeys.v14064, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 310), mark0, mark310, template25, [
       (EN.Certificate.SharedKeys.v14202, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 312), mark0, mark312, template25, [
       (EN.Certificate.SharedKeys.v14196, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 313), mark0, mark313, template25, [
       (EN.Certificate.SharedKeys.v14183, maskMove116)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 315), mark0, mark315, template25, [
      (EN.Certificate.SharedKeys.v14190, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 316), mark0, mark316, template26, [
       (EN.Certificate.SharedKeys.v14327, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 317), mark0, mark317, template26, [
       (EN.Certificate.SharedKeys.v14333, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 319), mark0, mark319, template26, [
       (EN.Certificate.SharedKeys.v14339, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 320), mark0, mark320, template26, [
       (EN.Certificate.SharedKeys.v14361, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 322), mark0, mark322, template26, [
       (EN.Certificate.SharedKeys.v14345, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 323), mark0, mark323, template26, [
       (EN.Certificate.SharedKeys.v14368, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 324), mark0, mark324, template26, [
       (EN.Certificate.SharedKeys.v14350, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 326), mark0, mark326, template26, [
       (EN.Certificate.SharedKeys.v14355, maskMove118)]⟩,
     ⟨(blockIndex 0), (blockIndex 327), mark0, mark327, template27, [
       (EN.Certificate.SharedKeys.v14419, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 328), mark0, mark328, template27, [
       (EN.Certificate.SharedKeys.v14425, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 330), mark0, mark330, template27, [
       (EN.Certificate.SharedKeys.v14431, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 331), mark0, mark331, template27, [
       (EN.Certificate.SharedKeys.v14403, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 332), mark0, mark332, template27, [
       (EN.Certificate.SharedKeys.v14453, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 334), mark0, mark334, template27, [
       (EN.Certificate.SharedKeys.v14437, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 335), mark0, mark335, template27, [
       (EN.Certificate.SharedKeys.v14460, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 336), mark0, mark336, template27, [
       (EN.Certificate.SharedKeys.v14442, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 338), mark0, mark338, template27, [
       (EN.Certificate.SharedKeys.v14447, maskMove128)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v02361, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template0, [
       (EN.Certificate.SharedKeys.v02372, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template1, [
       (EN.Certificate.SharedKeys.v02319, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 8), mark3, mark8, template2, [
       (EN.Certificate.SharedKeys.v04652, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template1, [
       (EN.Certificate.SharedKeys.v02368, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template2, [
       (EN.Certificate.SharedKeys.v04669, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template2, [
       (EN.Certificate.SharedKeys.v04674, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template1, [
       (EN.Certificate.SharedKeys.v02383, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 17), mark3, mark17, template2, [
       (EN.Certificate.SharedKeys.v04678, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template3, [
       (EN.Certificate.SharedKeys.v02315, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template4, [
       (EN.Certificate.SharedKeys.v05895, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 24), mark3, mark24, template3, [
       (EN.Certificate.SharedKeys.v02311, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template4, [
       (EN.Certificate.SharedKeys.v05918, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template3, [
       (EN.Certificate.SharedKeys.v02364, maskMove5)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template4, [
      (EN.Certificate.SharedKeys.v05948, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template3, [
       (EN.Certificate.SharedKeys.v02378, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template4, [
       (EN.Certificate.SharedKeys.v05934, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template4, [
       (EN.Certificate.SharedKeys.v05954, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template3, [
       (EN.Certificate.SharedKeys.v02375, maskMove5)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template4, [
       (EN.Certificate.SharedKeys.v05958, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template5, [
       (EN.Certificate.SharedKeys.v06830, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template5, [
       (EN.Certificate.SharedKeys.v06875, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 40), mark3, mark40, template5, [
       (EN.Certificate.SharedKeys.v06941, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 41), mark3, mark41, template5, [
       (EN.Certificate.SharedKeys.v06916, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 42), mark3, mark42, template5, [
       (EN.Certificate.SharedKeys.v06947, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 44), mark3, mark44, template5, [
       (EN.Certificate.SharedKeys.v06954, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 45), mark3, mark45, template5, [
       (EN.Certificate.SharedKeys.v06960, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 70), mark3, mark70, template9, [
       (EN.Certificate.SharedKeys.v08928, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template9, [
       (EN.Certificate.SharedKeys.v08976, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template9, [
       (EN.Certificate.SharedKeys.v09002, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template9, [
       (EN.Certificate.SharedKeys.v09008, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template9, [
       (EN.Certificate.SharedKeys.v09014, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 76), mark3, mark76, template9, [
       (EN.Certificate.SharedKeys.v09021, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template10, [
       (EN.Certificate.SharedKeys.v09376, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 81), mark3, mark81, template10, [
       (EN.Certificate.SharedKeys.v09413, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template10, [
       (EN.Certificate.SharedKeys.v09439, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template10, [
       (EN.Certificate.SharedKeys.v09413, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 84), mark3, mark84, template10, [
       (EN.Certificate.SharedKeys.v09444, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template10, [
       (EN.Certificate.SharedKeys.v09449, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template10, [
       (EN.Certificate.SharedKeys.v09449, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 151), mark3, mark151, template13, [
       (EN.Certificate.SharedKeys.v12149, maskMove53)]⟩,
     ⟨(blockIndex 3), (blockIndex 154), mark3, mark154, template13, [
       (EN.Certificate.SharedKeys.v12181, maskMove53)]⟩,
     ⟨(blockIndex 3), (blockIndex 155), mark3, mark155, template13, [
       (EN.Certificate.SharedKeys.v12186, maskMove53)]⟩,
     ⟨(blockIndex 3), (blockIndex 157), mark3, mark157, template13, [
       (EN.Certificate.SharedKeys.v12192, maskMove53)]⟩,
     ⟨(blockIndex 3), (blockIndex 161), mark3, mark161, template14, [
       (EN.Certificate.SharedKeys.v12245, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 164), mark3, mark164, template14, [
       (EN.Certificate.SharedKeys.v12262, maskMove58)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 165), mark3, mark165, template14, [
      (EN.Certificate.SharedKeys.v12245, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 166), mark3, mark166, template14, [
       (EN.Certificate.SharedKeys.v12266, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 168), mark3, mark168, template14, [
       (EN.Certificate.SharedKeys.v12266, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 172), mark3, mark172, template15, [
       (EN.Certificate.SharedKeys.v02309, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 173), mark3, mark173, template16, [
       (EN.Certificate.SharedKeys.v11953, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 178), mark3, mark178, template15, [
       (EN.Certificate.SharedKeys.v02362, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 179), mark3, mark179, template16, [
       (EN.Certificate.SharedKeys.v11943, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 180), mark3, mark180, template15, [
       (EN.Certificate.SharedKeys.v02373, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 181), mark3, mark181, template16, [
       (EN.Certificate.SharedKeys.v11959, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 186), mark3, mark186, template16, [
       (EN.Certificate.SharedKeys.v11948, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 187), mark3, mark187, template17, [
       (EN.Certificate.SharedKeys.v12450, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 190), mark3, mark190, template17, [
       (EN.Certificate.SharedKeys.v12445, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 191), mark3, mark191, template17, [
       (EN.Certificate.SharedKeys.v12456, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 192), mark3, mark192, template17, [
       (EN.Certificate.SharedKeys.v12465, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 195), mark3, mark195, template17, [
       (EN.Certificate.SharedKeys.v12460, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 196), mark3, mark196, template18, [
       (EN.Certificate.SharedKeys.v13041, maskMove89)]⟩,
     ⟨(blockIndex 3), (blockIndex 197), mark3, mark197, template18, [
       (EN.Certificate.SharedKeys.v13068, maskMove89)]⟩,
     ⟨(blockIndex 3), (blockIndex 199), mark3, mark199, template18, [
       (EN.Certificate.SharedKeys.v13105, maskMove89)]⟩,
     ⟨(blockIndex 3), (blockIndex 200), mark3, mark200, template18, [
       (EN.Certificate.SharedKeys.v13075, maskMove91)]⟩,
     ⟨(blockIndex 3), (blockIndex 202), mark3, mark202, template18, [
       (EN.Certificate.SharedKeys.v13111, maskMove91)]⟩,
     ⟨(blockIndex 3), (blockIndex 203), mark3, mark203, template18, [
       (EN.Certificate.SharedKeys.v13121, maskMove89)]⟩,
     ⟨(blockIndex 3), (blockIndex 204), mark3, mark204, template18, [
       (EN.Certificate.SharedKeys.v13115, maskMove89)]⟩,
     ⟨(blockIndex 3), (blockIndex 205), mark3, mark205, template19, [
       (EN.Certificate.SharedKeys.v13202, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 206), mark3, mark206, template19, [
       (EN.Certificate.SharedKeys.v13246, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 208), mark3, mark208, template19, [
       (EN.Certificate.SharedKeys.v13288, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 209), mark3, mark209, template19, [
       (EN.Certificate.SharedKeys.v13158, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 210), mark3, mark210, template19, [
       (EN.Certificate.SharedKeys.v13306, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 212), mark3, mark212, template19, [
       (EN.Certificate.SharedKeys.v13294, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 213), mark3, mark213, template19, [
       (EN.Certificate.SharedKeys.v13313, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 214), mark3, mark214, template19, [
       (EN.Certificate.SharedKeys.v13300, maskMove92)]⟩,
     ⟨(blockIndex 3), (blockIndex 234), mark3, mark234, template22, [
       (EN.Certificate.SharedKeys.v13846, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 236), mark3, mark236, template22, [
       (EN.Certificate.SharedKeys.v13901, maskMove100)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 237), mark3, mark237, template22, [
      (EN.Certificate.SharedKeys.v13933, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 238), mark3, mark238, template22, [
       (EN.Certificate.SharedKeys.v13952, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 239), mark3, mark239, template22, [
       (EN.Certificate.SharedKeys.v13958, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 240), mark3, mark240, template22, [
       (EN.Certificate.SharedKeys.v13939, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 243), mark3, mark243, template22, [
       (EN.Certificate.SharedKeys.v13946, maskMove100)]⟩,
     ⟨(blockIndex 3), (blockIndex 244), mark3, mark244, template23, [
       (EN.Certificate.SharedKeys.v14122, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 246), mark3, mark246, template23, [
       (EN.Certificate.SharedKeys.v14177, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 247), mark3, mark247, template23, [
       (EN.Certificate.SharedKeys.v14209, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 248), mark3, mark248, template23, [
       (EN.Certificate.SharedKeys.v14070, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 249), mark3, mark249, template23, [
       (EN.Certificate.SharedKeys.v14228, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 250), mark3, mark250, template23, [
       (EN.Certificate.SharedKeys.v14234, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 251), mark3, mark251, template23, [
       (EN.Certificate.SharedKeys.v14215, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 254), mark3, mark254, template23, [
       (EN.Certificate.SharedKeys.v14222, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 316), mark3, mark316, template26, [
       (EN.Certificate.SharedKeys.v14339, maskMove118)]⟩,
     ⟨(blockIndex 3), (blockIndex 319), mark3, mark319, template26, [
       (EN.Certificate.SharedKeys.v14374, maskMove118)]⟩,
     ⟨(blockIndex 3), (blockIndex 320), mark3, mark320, template26, [
       (EN.Certificate.SharedKeys.v14383, maskMove118)]⟩,
     ⟨(blockIndex 3), (blockIndex 322), mark3, mark322, template26, [
       (EN.Certificate.SharedKeys.v14355, maskMove123)]⟩,
     ⟨(blockIndex 3), (blockIndex 326), mark3, mark326, template26, [
       (EN.Certificate.SharedKeys.v14379, maskMove118)]⟩,
     ⟨(blockIndex 3), (blockIndex 327), mark3, mark327, template27, [
       (EN.Certificate.SharedKeys.v14431, maskMove128)]⟩,
     ⟨(blockIndex 3), (blockIndex 330), mark3, mark330, template27, [
       (EN.Certificate.SharedKeys.v14466, maskMove128)]⟩,
     ⟨(blockIndex 3), (blockIndex 331), mark3, mark331, template27, [
       (EN.Certificate.SharedKeys.v14409, maskMove128)]⟩,
     ⟨(blockIndex 3), (blockIndex 332), mark3, mark332, template27, [
       (EN.Certificate.SharedKeys.v14475, maskMove128)]⟩,
     ⟨(blockIndex 3), (blockIndex 334), mark3, mark334, template27, [
       (EN.Certificate.SharedKeys.v14447, maskMove133)]⟩,
     ⟨(blockIndex 3), (blockIndex 338), mark3, mark338, template27, [
       (EN.Certificate.SharedKeys.v14471, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), mark4, mark4, template0, [
       (EN.Certificate.SharedKeys.v02388, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), mark4, mark5, template0, [
       (EN.Certificate.SharedKeys.v02404, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), mark4, mark7, template1, [
       (EN.Certificate.SharedKeys.v02339, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 8), mark4, mark8, template2, [
       (EN.Certificate.SharedKeys.v04658, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), mark4, mark11, template1, [
       (EN.Certificate.SharedKeys.v02356, maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), mark4, mark12, template2, [
       (EN.Certificate.SharedKeys.v04664, maskMove11)]⟩,
     ⟨(blockIndex 4), (blockIndex 13), mark4, mark13, template1, [
       (EN.Certificate.SharedKeys.v02383, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), mark4, mark14, template2, [
       (EN.Certificate.SharedKeys.v04678, maskMove6)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 15), mark4, mark15, template2, [
      (EN.Certificate.SharedKeys.v04678, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), mark4, mark16, template1, [
       (EN.Certificate.SharedKeys.v02399, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), mark4, mark17, template2, [
       (EN.Certificate.SharedKeys.v04684, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), mark4, mark18, template1, [
       (EN.Certificate.SharedKeys.v02415, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), mark4, mark19, template2, [
       (EN.Certificate.SharedKeys.v04689, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), mark4, mark22, template3, [
       (EN.Certificate.SharedKeys.v02334, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), mark4, mark23, template4, [
       (EN.Certificate.SharedKeys.v05888, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 24), mark4, mark24, template3, [
       (EN.Certificate.SharedKeys.v02330, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), mark4, mark25, template4, [
       (EN.Certificate.SharedKeys.v05925, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), mark4, mark26, template3, [
       (EN.Certificate.SharedKeys.v02348, maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), mark4, mark27, template4, [
       (EN.Certificate.SharedKeys.v05930, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), mark4, mark28, template3, [
       (EN.Certificate.SharedKeys.v02378, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), mark4, mark29, template4, [
       (EN.Certificate.SharedKeys.v05934, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), mark4, mark30, template3, [
       (EN.Certificate.SharedKeys.v02394, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), mark4, mark31, template4, [
       (EN.Certificate.SharedKeys.v05905, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), mark4, mark32, template3, [
       (EN.Certificate.SharedKeys.v02411, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), mark4, mark33, template4, [
       (EN.Certificate.SharedKeys.v05912, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), mark4, mark34, template4, [
       (EN.Certificate.SharedKeys.v05918, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), mark4, mark35, template3, [
       (EN.Certificate.SharedKeys.v02407, maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), mark4, mark36, template4, [
       (EN.Certificate.SharedKeys.v05941, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), mark4, mark37, template5, [
       (EN.Certificate.SharedKeys.v06836, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), mark4, mark38, template5, [
       (EN.Certificate.SharedKeys.v06882, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 39), mark4, mark39, template5, [
       (EN.Certificate.SharedKeys.v06889, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), mark4, mark40, template5, [
       (EN.Certificate.SharedKeys.v06947, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), mark4, mark41, template5, [
       (EN.Certificate.SharedKeys.v06922, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), mark4, mark42, template5, [
       (EN.Certificate.SharedKeys.v06966, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), mark4, mark43, template5, [
       (EN.Certificate.SharedKeys.v06973, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), mark4, mark44, template5, [
       (EN.Certificate.SharedKeys.v06979, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 45), mark4, mark45, template5, [
       (EN.Certificate.SharedKeys.v06986, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), mark4, mark70, template9, [
       (EN.Certificate.SharedKeys.v08935, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), mark4, mark72, template9, [
       (EN.Certificate.SharedKeys.v08982, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), mark4, mark73, template9, [
       (EN.Certificate.SharedKeys.v09008, maskMove29)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 74), mark4, mark74, template9, [
      (EN.Certificate.SharedKeys.v09028, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), mark4, mark75, template9, [
       (EN.Certificate.SharedKeys.v09034, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), mark4, mark76, template9, [
       (EN.Certificate.SharedKeys.v09041, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), mark4, mark79, template10, [
       (EN.Certificate.SharedKeys.v09382, maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), mark4, mark81, template10, [
       (EN.Certificate.SharedKeys.v09419, maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), mark4, mark82, template10, [
       (EN.Certificate.SharedKeys.v09444, maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), mark4, mark83, template10, [
       (EN.Certificate.SharedKeys.v09419, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), mark4, mark84, template10, [
       (EN.Certificate.SharedKeys.v09456, maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), mark4, mark85, template10, [
       (EN.Certificate.SharedKeys.v09461, maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), mark4, mark86, template10, [
       (EN.Certificate.SharedKeys.v09461, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), mark4, mark89, template28, [
       (EN.Certificate.SharedKeys.v02327, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), mark4, mark90, template29, [
       (EN.Certificate.SharedKeys.v05941, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), mark4, mark93, template28, [
       (EN.Certificate.SharedKeys.v02352, maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), mark4, mark94, template29, [
       (EN.Certificate.SharedKeys.v05901, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), mark4, mark95, template28, [
       (EN.Certificate.SharedKeys.v02375, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), mark4, mark96, template29, [
       (EN.Certificate.SharedKeys.v05958, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), mark4, mark97, template28, [
       (EN.Certificate.SharedKeys.v02391, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), mark4, mark98, template29, [
       (EN.Certificate.SharedKeys.v05964, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), mark4, mark99, template28, [
       (EN.Certificate.SharedKeys.v02407, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 100), mark4, mark100, template29, [
       (EN.Certificate.SharedKeys.v05941, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 103), mark4, mark103, template29, [
       (EN.Certificate.SharedKeys.v05958, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 104), mark4, mark104, template30, [
       (EN.Certificate.SharedKeys.v06903, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 106), mark4, mark106, template30, [
       (EN.Certificate.SharedKeys.v06849, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 107), mark4, mark107, template30, [
       (EN.Certificate.SharedKeys.v06960, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 108), mark4, mark108, template30, [
       (EN.Certificate.SharedKeys.v06935, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 109), mark4, mark109, template30, [
       (EN.Certificate.SharedKeys.v07005, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 110), mark4, mark110, template30, [
       (EN.Certificate.SharedKeys.v06986, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 112), mark4, mark112, template30, [
       (EN.Certificate.SharedKeys.v06999, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 113), mark4, mark113, template31, [
       (EN.Certificate.SharedKeys.v08942, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 114), mark4, mark114, template31, [
       (EN.Certificate.SharedKeys.v08988, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 115), mark4, mark115, template31, [
       (EN.Certificate.SharedKeys.v08956, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 116), mark4, mark116, template31, [
       (EN.Certificate.SharedKeys.v09014, maskMove41)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 117), mark4, mark117, template31, [
      (EN.Certificate.SharedKeys.v09048, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 118), mark4, mark118, template31, [
       (EN.Certificate.SharedKeys.v09034, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 119), mark4, mark119, template31, [
       (EN.Certificate.SharedKeys.v09055, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), mark4, mark120, template31, [
       (EN.Certificate.SharedKeys.v09062, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 121), mark4, mark121, template31, [
       (EN.Certificate.SharedKeys.v09068, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), mark4, mark122, template32, [
       (EN.Certificate.SharedKeys.v09388, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 123), mark4, mark123, template32, [
       (EN.Certificate.SharedKeys.v09425, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 124), mark4, mark124, template32, [
       (EN.Certificate.SharedKeys.v09395, maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), mark4, mark125, template32, [
       (EN.Certificate.SharedKeys.v09449, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 126), mark4, mark126, template32, [
       (EN.Certificate.SharedKeys.v09432, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 127), mark4, mark127, template32, [
       (EN.Certificate.SharedKeys.v09468, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), mark4, mark128, template32, [
       (EN.Certificate.SharedKeys.v09461, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), mark4, mark129, template32, [
       (EN.Certificate.SharedKeys.v09475, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 130), mark4, mark130, template32, [
       (EN.Certificate.SharedKeys.v09481, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), mark4, mark131, template32, [
       (EN.Certificate.SharedKeys.v09487, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 151), mark4, mark151, template13, [
       (EN.Certificate.SharedKeys.v12155, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 153), mark4, mark153, template13, [
       (EN.Certificate.SharedKeys.v12168, maskMove55)]⟩,
     ⟨(blockIndex 4), (blockIndex 154), mark4, mark154, template13, [
       (EN.Certificate.SharedKeys.v12186, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 155), mark4, mark155, template13, [
       (EN.Certificate.SharedKeys.v12198, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 156), mark4, mark156, template13, [
       (EN.Certificate.SharedKeys.v12204, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 157), mark4, mark157, template13, [
       (EN.Certificate.SharedKeys.v12210, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 160), mark4, mark160, template13, [
       (EN.Certificate.SharedKeys.v12217, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 161), mark4, mark161, template14, [
       (EN.Certificate.SharedKeys.v12250, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 163), mark4, mark163, template14, [
       (EN.Certificate.SharedKeys.v12256, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 164), mark4, mark164, template14, [
       (EN.Certificate.SharedKeys.v12266, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 165), mark4, mark165, template14, [
       (EN.Certificate.SharedKeys.v12256, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 166), mark4, mark166, template14, [
       (EN.Certificate.SharedKeys.v12271, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 167), mark4, mark167, template14, [
       (EN.Certificate.SharedKeys.v12276, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 168), mark4, mark168, template14, [
       (EN.Certificate.SharedKeys.v12276, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 171), mark4, mark171, template14, [
       (EN.Certificate.SharedKeys.v12282, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 172), mark4, mark172, template15, [
       (EN.Certificate.SharedKeys.v02325, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 173), mark4, mark173, template16, [
       (EN.Certificate.SharedKeys.v11994, maskMove74)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 176), mark4, mark176, template15, [
      (EN.Certificate.SharedKeys.v02346, maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 177), mark4, mark177, template16, [
       (EN.Certificate.SharedKeys.v12001, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 178), mark4, mark178, template15, [
       (EN.Certificate.SharedKeys.v02373, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 179), mark4, mark179, template16, [
       (EN.Certificate.SharedKeys.v11959, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 180), mark4, mark180, template15, [
       (EN.Certificate.SharedKeys.v02389, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 181), mark4, mark181, template16, [
       (EN.Certificate.SharedKeys.v12007, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 182), mark4, mark182, template15, [
       (EN.Certificate.SharedKeys.v02405, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 183), mark4, mark183, template16, [
       (EN.Certificate.SharedKeys.v12013, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 186), mark4, mark186, template16, [
       (EN.Certificate.SharedKeys.v11976, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 187), mark4, mark187, template17, [
       (EN.Certificate.SharedKeys.v12486, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 189), mark4, mark189, template17, [
       (EN.Certificate.SharedKeys.v12492, maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 190), mark4, mark190, template17, [
       (EN.Certificate.SharedKeys.v12465, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 191), mark4, mark191, template17, [
       (EN.Certificate.SharedKeys.v12465, maskMove80)]⟩,
     ⟨(blockIndex 4), (blockIndex 192), mark4, mark192, template17, [
       (EN.Certificate.SharedKeys.v12506, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 193), mark4, mark193, template17, [
       (EN.Certificate.SharedKeys.v12511, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 195), mark4, mark195, template17, [
       (EN.Certificate.SharedKeys.v12501, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 196), mark4, mark196, template18, [
       (EN.Certificate.SharedKeys.v13034, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 197), mark4, mark197, template18, [
       (EN.Certificate.SharedKeys.v13089, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 198), mark4, mark198, template18, [
       (EN.Certificate.SharedKeys.v13094, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 199), mark4, mark199, template18, [
       (EN.Certificate.SharedKeys.v13075, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 200), mark4, mark200, template18, [
       (EN.Certificate.SharedKeys.v13055, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 201), mark4, mark201, template18, [
       (EN.Certificate.SharedKeys.v13062, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 202), mark4, mark202, template18, [
       (EN.Certificate.SharedKeys.v13068, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 203), mark4, mark203, template18, [
       (EN.Certificate.SharedKeys.v13098, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 204), mark4, mark204, template18, [
       (EN.Certificate.SharedKeys.v13082, maskMove91)]⟩,
     ⟨(blockIndex 4), (blockIndex 205), mark4, mark205, template19, [
       (EN.Certificate.SharedKeys.v13220, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 206), mark4, mark206, template19, [
       (EN.Certificate.SharedKeys.v13267, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 207), mark4, mark207, template19, [
       (EN.Certificate.SharedKeys.v13274, maskMove93)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), mark4, mark208, template19, [
       (EN.Certificate.SharedKeys.v13306, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), mark4, mark209, template19, [
       (EN.Certificate.SharedKeys.v13176, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 210), mark4, mark210, template19, [
       (EN.Certificate.SharedKeys.v13363, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 211), mark4, mark211, template19, [
       (EN.Certificate.SharedKeys.v13370, maskMove92)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 212), mark4, mark212, template19, [
      (EN.Certificate.SharedKeys.v13331, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 213), mark4, mark213, template19, [
       (EN.Certificate.SharedKeys.v13376, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), mark4, mark214, template19, [
       (EN.Certificate.SharedKeys.v13350, maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 234), mark4, mark234, template22, [
       (EN.Certificate.SharedKeys.v13874, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 236), mark4, mark236, template22, [
       (EN.Certificate.SharedKeys.v13920, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 237), mark4, mark237, template22, [
       (EN.Certificate.SharedKeys.v13952, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 238), mark4, mark238, template22, [
       (EN.Certificate.SharedKeys.v14025, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 239), mark4, mark239, template22, [
       (EN.Certificate.SharedKeys.v14031, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 240), mark4, mark240, template22, [
       (EN.Certificate.SharedKeys.v13985, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 243), mark4, mark243, template22, [
       (EN.Certificate.SharedKeys.v14012, maskMove100)]⟩,
     ⟨(blockIndex 4), (blockIndex 244), mark4, mark244, template23, [
       (EN.Certificate.SharedKeys.v14150, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 246), mark4, mark246, template23, [
       (EN.Certificate.SharedKeys.v14196, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 247), mark4, mark247, template23, [
       (EN.Certificate.SharedKeys.v14228, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 248), mark4, mark248, template23, [
       (EN.Certificate.SharedKeys.v14089, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 249), mark4, mark249, template23, [
       (EN.Certificate.SharedKeys.v14301, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 250), mark4, mark250, template23, [
       (EN.Certificate.SharedKeys.v14307, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 251), mark4, mark251, template23, [
       (EN.Certificate.SharedKeys.v14261, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 254), mark4, mark254, template23, [
       (EN.Certificate.SharedKeys.v14288, maskMove102)]⟩,
     ⟨(blockIndex 4), (blockIndex 255), mark4, mark255, template33, [
       (EN.Certificate.SharedKeys.v13098, maskMove104)]⟩,
     ⟨(blockIndex 4), (blockIndex 257), mark4, mark257, template33, [
       (EN.Certificate.SharedKeys.v13051, maskMove106)]⟩,
     ⟨(blockIndex 4), (blockIndex 258), mark4, mark258, template33, [
       (EN.Certificate.SharedKeys.v13121, maskMove104)]⟩,
     ⟨(blockIndex 4), (blockIndex 259), mark4, mark259, template33, [
       (EN.Certificate.SharedKeys.v13135, maskMove106)]⟩,
     ⟨(blockIndex 4), (blockIndex 260), mark4, mark260, template33, [
       (EN.Certificate.SharedKeys.v13098, maskMove106)]⟩,
     ⟨(blockIndex 4), (blockIndex 262), mark4, mark262, template33, [
       (EN.Certificate.SharedKeys.v13121, maskMove106)]⟩,
     ⟨(blockIndex 4), (blockIndex 263), mark4, mark263, template33, [
       (EN.Certificate.SharedKeys.v13131, maskMove106)]⟩,
     ⟨(blockIndex 4), (blockIndex 264), mark4, mark264, template34, [
       (EN.Certificate.SharedKeys.v13281, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 266), mark4, mark266, template34, [
       (EN.Certificate.SharedKeys.v13227, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 267), mark4, mark267, template34, [
       (EN.Certificate.SharedKeys.v13313, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 268), mark4, mark268, template34, [
       (EN.Certificate.SharedKeys.v13183, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 269), mark4, mark269, template34, [
       (EN.Certificate.SharedKeys.v13383, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 270), mark4, mark270, template34, [
       (EN.Certificate.SharedKeys.v13376, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 272), mark4, mark272, template34, [
       (EN.Certificate.SharedKeys.v13338, maskMove108)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 273), mark4, mark273, template34, [
      (EN.Certificate.SharedKeys.v13357, maskMove108)]⟩,
     ⟨(blockIndex 4), (blockIndex 274), mark4, mark274, template35, [
       (EN.Certificate.SharedKeys.v13881, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 275), mark4, mark275, template35, [
       (EN.Certificate.SharedKeys.v13926, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 276), mark4, mark276, template35, [
       (EN.Certificate.SharedKeys.v13888, maskMove111)]⟩,
     ⟨(blockIndex 4), (blockIndex 277), mark4, mark277, template35, [
       (EN.Certificate.SharedKeys.v13958, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 278), mark4, mark278, template35, [
       (EN.Certificate.SharedKeys.v14038, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 279), mark4, mark279, template35, [
       (EN.Certificate.SharedKeys.v14031, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 280), mark4, mark280, template35, [
       (EN.Certificate.SharedKeys.v13992, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 281), mark4, mark281, template35, [
       (EN.Certificate.SharedKeys.v14045, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 282), mark4, mark282, template35, [
       (EN.Certificate.SharedKeys.v13999, maskMove111)]⟩,
     ⟨(blockIndex 4), (blockIndex 283), mark4, mark283, template35, [
       (EN.Certificate.SharedKeys.v14018, maskMove110)]⟩,
     ⟨(blockIndex 4), (blockIndex 284), mark4, mark284, template36, [
       (EN.Certificate.SharedKeys.v14157, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 285), mark4, mark285, template36, [
       (EN.Certificate.SharedKeys.v14202, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 286), mark4, mark286, template36, [
       (EN.Certificate.SharedKeys.v14164, maskMove113)]⟩,
     ⟨(blockIndex 4), (blockIndex 287), mark4, mark287, template36, [
       (EN.Certificate.SharedKeys.v14234, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 288), mark4, mark288, template36, [
       (EN.Certificate.SharedKeys.v14095, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 289), mark4, mark289, template36, [
       (EN.Certificate.SharedKeys.v14314, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 290), mark4, mark290, template36, [
       (EN.Certificate.SharedKeys.v14307, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 291), mark4, mark291, template36, [
       (EN.Certificate.SharedKeys.v14268, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 292), mark4, mark292, template36, [
       (EN.Certificate.SharedKeys.v14321, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 293), mark4, mark293, template36, [
       (EN.Certificate.SharedKeys.v14275, maskMove113)]⟩,
     ⟨(blockIndex 4), (blockIndex 294), mark4, mark294, template36, [
       (EN.Certificate.SharedKeys.v14294, maskMove112)]⟩,
     ⟨(blockIndex 4), (blockIndex 316), mark4, mark316, template26, [
       (EN.Certificate.SharedKeys.v14361, maskMove118)]⟩,
     ⟨(blockIndex 4), (blockIndex 318), mark4, mark318, template26, [
       (EN.Certificate.SharedKeys.v14368, maskMove120)]⟩,
     ⟨(blockIndex 4), (blockIndex 319), mark4, mark319, template26, [
       (EN.Certificate.SharedKeys.v14383, maskMove118)]⟩,
     ⟨(blockIndex 4), (blockIndex 320), mark4, mark320, template26, [
       (EN.Certificate.SharedKeys.v14389, maskMove118)]⟩,
     ⟨(blockIndex 4), (blockIndex 321), mark4, mark321, template26, [
       (EN.Certificate.SharedKeys.v14394, maskMove118)]⟩,
     ⟨(blockIndex 4), (blockIndex 322), mark4, mark322, template26, [
       (EN.Certificate.SharedKeys.v14361, maskMove123)]⟩,
     ⟨(blockIndex 4), (blockIndex 325), mark4, mark325, template26, [
       (EN.Certificate.SharedKeys.v14368, maskMove125)]⟩,
     ⟨(blockIndex 4), (blockIndex 326), mark4, mark326, template26, [
       (EN.Certificate.SharedKeys.v14383, maskMove123)]⟩,
     ⟨(blockIndex 4), (blockIndex 327), mark4, mark327, template27, [
       (EN.Certificate.SharedKeys.v14453, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 329), mark4, mark329, template27, [
       (EN.Certificate.SharedKeys.v14460, maskMove130)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 330), mark4, mark330, template27, [
      (EN.Certificate.SharedKeys.v14475, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 331), mark4, mark331, template27, [
       (EN.Certificate.SharedKeys.v14414, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 332), mark4, mark332, template27, [
       (EN.Certificate.SharedKeys.v14481, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 333), mark4, mark333, template27, [
       (EN.Certificate.SharedKeys.v14486, maskMove128)]⟩,
     ⟨(blockIndex 4), (blockIndex 334), mark4, mark334, template27, [
       (EN.Certificate.SharedKeys.v14453, maskMove133)]⟩,
     ⟨(blockIndex 4), (blockIndex 337), mark4, mark337, template27, [
       (EN.Certificate.SharedKeys.v14460, maskMove135)]⟩,
     ⟨(blockIndex 4), (blockIndex 338), mark4, mark338, template27, [
       (EN.Certificate.SharedKeys.v14475, maskMove133)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template37, [
       (EN.Certificate.SharedKeys.v02291, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 8), mark7, mark8, template38, [
       (EN.Certificate.SharedKeys.v04646, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template37, [
       (EN.Certificate.SharedKeys.v02307, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 10), mark7, mark10, template38, [
       (EN.Certificate.SharedKeys.v04651, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), mark7, mark13, template37, [
       (EN.Certificate.SharedKeys.v02323, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), mark7, mark14, template38, [
       (EN.Certificate.SharedKeys.v04657, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), mark7, mark15, template38, [
       (EN.Certificate.SharedKeys.v04657, maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), mark7, mark16, template37, [
       (EN.Certificate.SharedKeys.v02344, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), mark7, mark17, template38, [
       (EN.Certificate.SharedKeys.v04663, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), mark7, mark20, template37, [
       (EN.Certificate.SharedKeys.v02360, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), mark7, mark21, template38, [
       (EN.Certificate.SharedKeys.v04668, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template39, [
       (EN.Certificate.SharedKeys.v02290, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 23), mark7, mark23, template40, [
       (EN.Certificate.SharedKeys.v05887, maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 24), mark7, mark24, template39, [
       (EN.Certificate.SharedKeys.v02306, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), mark7, mark25, template40, [
       (EN.Certificate.SharedKeys.v05894, maskMove17)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), mark7, mark28, template39, [
       (EN.Certificate.SharedKeys.v02322, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), mark7, mark29, template40, [
       (EN.Certificate.SharedKeys.v05900, maskMove17)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), mark7, mark30, template39, [
       (EN.Certificate.SharedKeys.v02343, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template40, [
       (EN.Certificate.SharedKeys.v05893, maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 34), mark7, mark34, template40, [
       (EN.Certificate.SharedKeys.v05899, maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), mark7, mark35, template39, [
       (EN.Certificate.SharedKeys.v02359, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template40, [
       (EN.Certificate.SharedKeys.v05904, maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), mark7, mark37, template41, [
       (EN.Certificate.SharedKeys.v06816, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), mark7, mark38, template41, [
       (EN.Certificate.SharedKeys.v06823, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), mark7, mark40, template41, [
       (EN.Certificate.SharedKeys.v06835, maskMove21)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template41, [
      (EN.Certificate.SharedKeys.v06829, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template41, [
       (EN.Certificate.SharedKeys.v06842, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), mark7, mark44, template41, [
       (EN.Certificate.SharedKeys.v06848, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), mark7, mark45, template41, [
       (EN.Certificate.SharedKeys.v06854, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template42, [
       (EN.Certificate.SharedKeys.v02289, maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template43, [
       (EN.Certificate.SharedKeys.v05911, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template42, [
       (EN.Certificate.SharedKeys.v02306, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template43, [
       (EN.Certificate.SharedKeys.v05894, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), mark7, mark50, template42, [
       (EN.Certificate.SharedKeys.v02305, maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), mark7, mark51, template43, [
       (EN.Certificate.SharedKeys.v05917, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), mark7, mark52, template42, [
       (EN.Certificate.SharedKeys.v02321, maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), mark7, mark53, template43, [
       (EN.Certificate.SharedKeys.v05924, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template42, [
       (EN.Certificate.SharedKeys.v02342, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), mark7, mark55, template43, [
       (EN.Certificate.SharedKeys.v05929, maskMove25)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template42, [
       (EN.Certificate.SharedKeys.v02341, maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template43, [
       (EN.Certificate.SharedKeys.v05947, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), mark7, mark58, template42, [
       (EN.Certificate.SharedKeys.v02358, maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), mark7, mark59, template43, [
       (EN.Certificate.SharedKeys.v05933, maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template43, [
       (EN.Certificate.SharedKeys.v05940, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template44, [
       (EN.Certificate.SharedKeys.v06861, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template44, [
       (EN.Certificate.SharedKeys.v06823, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), mark7, mark63, template44, [
       (EN.Certificate.SharedKeys.v06867, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), mark7, mark64, template44, [
       (EN.Certificate.SharedKeys.v06881, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template44, [
       (EN.Certificate.SharedKeys.v06874, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), mark7, mark66, template44, [
       (EN.Certificate.SharedKeys.v06888, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template44, [
       (EN.Certificate.SharedKeys.v06909, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), mark7, mark68, template44, [
       (EN.Certificate.SharedKeys.v06895, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template44, [
       (EN.Certificate.SharedKeys.v06902, maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template45, [
       (EN.Certificate.SharedKeys.v08914, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), mark7, mark71, template45, [
       (EN.Certificate.SharedKeys.v08920, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template45, [
       (EN.Certificate.SharedKeys.v08927, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), mark7, mark73, template45, [
       (EN.Certificate.SharedKeys.v08934, maskMove29)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template45, [
      (EN.Certificate.SharedKeys.v08941, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), mark7, mark75, template45, [
       (EN.Certificate.SharedKeys.v08948, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), mark7, mark76, template45, [
       (EN.Certificate.SharedKeys.v08955, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template45, [
       (EN.Certificate.SharedKeys.v08962, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), mark7, mark78, template45, [
       (EN.Certificate.SharedKeys.v08969, maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), mark7, mark79, template46, [
       (EN.Certificate.SharedKeys.v09363, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), mark7, mark80, template46, [
       (EN.Certificate.SharedKeys.v09368, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), mark7, mark81, template46, [
       (EN.Certificate.SharedKeys.v09375, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 82), mark7, mark82, template46, [
       (EN.Certificate.SharedKeys.v09381, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), mark7, mark83, template46, [
       (EN.Certificate.SharedKeys.v09375, maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), mark7, mark84, template46, [
       (EN.Certificate.SharedKeys.v09387, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), mark7, mark85, template46, [
       (EN.Certificate.SharedKeys.v09394, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 86), mark7, mark86, template46, [
       (EN.Certificate.SharedKeys.v09394, maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), mark7, mark87, template46, [
       (EN.Certificate.SharedKeys.v09401, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), mark7, mark88, template46, [
       (EN.Certificate.SharedKeys.v09401, maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), mark7, mark132, template47, [
       (EN.Certificate.SharedKeys.v08975, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template47, [
       (EN.Certificate.SharedKeys.v08927, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), mark7, mark135, template47, [
       (EN.Certificate.SharedKeys.v08981, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template47, [
       (EN.Certificate.SharedKeys.v08994, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template47, [
       (EN.Certificate.SharedKeys.v08987, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template47, [
       (EN.Certificate.SharedKeys.v09001, maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), mark7, mark141, template48, [
       (EN.Certificate.SharedKeys.v09407, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template48, [
       (EN.Certificate.SharedKeys.v09375, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), mark7, mark144, template48, [
       (EN.Certificate.SharedKeys.v09418, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template48, [
       (EN.Certificate.SharedKeys.v09412, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template48, [
       (EN.Certificate.SharedKeys.v09431, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template48, [
       (EN.Certificate.SharedKeys.v09424, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template48, [
       (EN.Certificate.SharedKeys.v09438, maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), mark7, mark151, template49, [
       (EN.Certificate.SharedKeys.v12142, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template49, [
       (EN.Certificate.SharedKeys.v12148, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), mark7, mark154, template49, [
       (EN.Certificate.SharedKeys.v12154, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template49, [
       (EN.Certificate.SharedKeys.v12161, maskMove53)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 157), mark7, mark157, template49, [
      (EN.Certificate.SharedKeys.v12167, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), mark7, mark158, template49, [
       (EN.Certificate.SharedKeys.v12173, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), mark7, mark159, template49, [
       (EN.Certificate.SharedKeys.v12180, maskMove53)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), mark7, mark161, template50, [
       (EN.Certificate.SharedKeys.v12239, maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), mark7, mark162, template50, [
       (EN.Certificate.SharedKeys.v12244, maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), mark7, mark164, template50, [
       (EN.Certificate.SharedKeys.v12249, maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), mark7, mark165, template50, [
       (EN.Certificate.SharedKeys.v12244, maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), mark7, mark166, template50, [
       (EN.Certificate.SharedKeys.v12255, maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), mark7, mark168, template50, [
       (EN.Certificate.SharedKeys.v12255, maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), mark7, mark169, template50, [
       (EN.Certificate.SharedKeys.v12261, maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), mark7, mark170, template50, [
       (EN.Certificate.SharedKeys.v12261, maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), mark7, mark172, template51, [
       (EN.Certificate.SharedKeys.v02288, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), mark7, mark173, template52, [
       (EN.Certificate.SharedKeys.v11986, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), mark7, mark174, template51, [
       (EN.Certificate.SharedKeys.v02304, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 175), mark7, mark175, template52, [
       (EN.Certificate.SharedKeys.v11992, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 178), mark7, mark178, template51, [
       (EN.Certificate.SharedKeys.v02320, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), mark7, mark179, template52, [
       (EN.Certificate.SharedKeys.v11957, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), mark7, mark180, template51, [
       (EN.Certificate.SharedKeys.v02340, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), mark7, mark181, template52, [
       (EN.Certificate.SharedKeys.v11999, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), mark7, mark184, template51, [
       (EN.Certificate.SharedKeys.v02357, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), mark7, mark185, template52, [
       (EN.Certificate.SharedKeys.v12005, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), mark7, mark186, template52, [
       (EN.Certificate.SharedKeys.v11974, maskMove74)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), mark7, mark187, template53, [
       (EN.Certificate.SharedKeys.v12475, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), mark7, mark188, template53, [
       (EN.Certificate.SharedKeys.v12480, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), mark7, mark190, template53, [
       (EN.Certificate.SharedKeys.v12455, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), mark7, mark191, template53, [
       (EN.Certificate.SharedKeys.v12455, maskMove80)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), mark7, mark192, template53, [
       (EN.Certificate.SharedKeys.v12491, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), mark7, mark194, template53, [
       (EN.Certificate.SharedKeys.v12496, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), mark7, mark195, template53, [
       (EN.Certificate.SharedKeys.v12485, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), mark7, mark196, template54, [
       (EN.Certificate.SharedKeys.v13033, maskMove91)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), mark7, mark197, template54, [
       (EN.Certificate.SharedKeys.v13040, maskMove89)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), mark7, mark199, template54, [
       (EN.Certificate.SharedKeys.v13046, maskMove89)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 200), mark7, mark200, template54, [
      (EN.Certificate.SharedKeys.v13038, maskMove91)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), mark7, mark202, template54, [
       (EN.Certificate.SharedKeys.v13044, maskMove91)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), mark7, mark203, template54, [
       (EN.Certificate.SharedKeys.v13054, maskMove91)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), mark7, mark204, template54, [
       (EN.Certificate.SharedKeys.v13050, maskMove91)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), mark7, mark205, template55, [
       (EN.Certificate.SharedKeys.v13194, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), mark7, mark206, template55, [
       (EN.Certificate.SharedKeys.v13201, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), mark7, mark208, template55, [
       (EN.Certificate.SharedKeys.v13207, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), mark7, mark209, template55, [
       (EN.Certificate.SharedKeys.v13150, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), mark7, mark210, template55, [
       (EN.Certificate.SharedKeys.v13226, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), mark7, mark212, template55, [
       (EN.Certificate.SharedKeys.v13213, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), mark7, mark213, template55, [
       (EN.Certificate.SharedKeys.v13232, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), mark7, mark214, template55, [
       (EN.Certificate.SharedKeys.v13219, maskMove92)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), mark7, mark215, template56, [
       (EN.Certificate.SharedKeys.v13061, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), mark7, mark216, template56, [
       (EN.Certificate.SharedKeys.v13040, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), mark7, mark217, template56, [
       (EN.Certificate.SharedKeys.v13067, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), mark7, mark218, template56, [
       (EN.Certificate.SharedKeys.v13074, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), mark7, mark219, template56, [
       (EN.Certificate.SharedKeys.v13093, maskMove96)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), mark7, mark220, template56, [
       (EN.Certificate.SharedKeys.v13104, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), mark7, mark221, template56, [
       (EN.Certificate.SharedKeys.v13097, maskMove97)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), mark7, mark222, template56, [
       (EN.Certificate.SharedKeys.v13081, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), mark7, mark223, template56, [
       (EN.Certificate.SharedKeys.v13088, maskMove94)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), mark7, mark224, template57, [
       (EN.Certificate.SharedKeys.v13239, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), mark7, mark225, template57, [
       (EN.Certificate.SharedKeys.v13201, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), mark7, mark226, template57, [
       (EN.Certificate.SharedKeys.v13245, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), mark7, mark227, template57, [
       (EN.Certificate.SharedKeys.v13252, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 228), mark7, mark228, template57, [
       (EN.Certificate.SharedKeys.v13157, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 229), mark7, mark229, template57, [
       (EN.Certificate.SharedKeys.v13273, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 230), mark7, mark230, template57, [
       (EN.Certificate.SharedKeys.v13287, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 231), mark7, mark231, template57, [
       (EN.Certificate.SharedKeys.v13280, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 232), mark7, mark232, template57, [
       (EN.Certificate.SharedKeys.v13259, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 233), mark7, mark233, template57, [
       (EN.Certificate.SharedKeys.v13266, maskMove98)]⟩,
     ⟨(blockIndex 7), (blockIndex 234), mark7, mark234, template58, [
       (EN.Certificate.SharedKeys.v13832, maskMove100)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 235), mark7, mark235, template58, [
      (EN.Certificate.SharedKeys.v13838, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 236), mark7, mark236, template58, [
       (EN.Certificate.SharedKeys.v13845, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 237), mark7, mark237, template58, [
       (EN.Certificate.SharedKeys.v13852, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 238), mark7, mark238, template58, [
       (EN.Certificate.SharedKeys.v13880, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 239), mark7, mark239, template58, [
       (EN.Certificate.SharedKeys.v13887, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 240), mark7, mark240, template58, [
       (EN.Certificate.SharedKeys.v13859, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 241), mark7, mark241, template58, [
       (EN.Certificate.SharedKeys.v13894, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 242), mark7, mark242, template58, [
       (EN.Certificate.SharedKeys.v13866, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 243), mark7, mark243, template58, [
       (EN.Certificate.SharedKeys.v13873, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 244), mark7, mark244, template59, [
       (EN.Certificate.SharedKeys.v14108, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 245), mark7, mark245, template59, [
       (EN.Certificate.SharedKeys.v14114, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 246), mark7, mark246, template59, [
       (EN.Certificate.SharedKeys.v14121, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 247), mark7, mark247, template59, [
       (EN.Certificate.SharedKeys.v14128, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 248), mark7, mark248, template59, [
       (EN.Certificate.SharedKeys.v14063, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 249), mark7, mark249, template59, [
       (EN.Certificate.SharedKeys.v14156, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 250), mark7, mark250, template59, [
       (EN.Certificate.SharedKeys.v14163, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 251), mark7, mark251, template59, [
       (EN.Certificate.SharedKeys.v14135, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 252), mark7, mark252, template59, [
       (EN.Certificate.SharedKeys.v14170, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 253), mark7, mark253, template59, [
       (EN.Certificate.SharedKeys.v14142, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 254), mark7, mark254, template59, [
       (EN.Certificate.SharedKeys.v14149, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), mark7, mark295, template60, [
       (EN.Certificate.SharedKeys.v13900, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), mark7, mark296, template60, [
       (EN.Certificate.SharedKeys.v13845, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), mark7, mark298, template60, [
       (EN.Certificate.SharedKeys.v13906, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), mark7, mark299, template60, [
       (EN.Certificate.SharedKeys.v13932, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), mark7, mark301, template60, [
       (EN.Certificate.SharedKeys.v13925, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 302), mark7, mark302, template60, [
       (EN.Certificate.SharedKeys.v13913, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 304), mark7, mark304, template60, [
       (EN.Certificate.SharedKeys.v13919, maskMove114)]⟩,
     ⟨(blockIndex 7), (blockIndex 305), mark7, mark305, template61, [
       (EN.Certificate.SharedKeys.v14176, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 306), mark7, mark306, template61, [
       (EN.Certificate.SharedKeys.v14121, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 308), mark7, mark308, template61, [
       (EN.Certificate.SharedKeys.v14182, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 309), mark7, mark309, template61, [
       (EN.Certificate.SharedKeys.v14069, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 310), mark7, mark310, template61, [
       (EN.Certificate.SharedKeys.v14208, maskMove116)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0704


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
    [⟨(blockIndex 7), (blockIndex 312), mark7, mark312, template61, [
      (EN.Certificate.SharedKeys.v14201, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 313), mark7, mark313, template61, [
       (EN.Certificate.SharedKeys.v14189, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 315), mark7, mark315, template61, [
       (EN.Certificate.SharedKeys.v14195, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 316), mark7, mark316, template62, [
       (EN.Certificate.SharedKeys.v14332, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 317), mark7, mark317, template62, [
       (EN.Certificate.SharedKeys.v14338, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 319), mark7, mark319, template62, [
       (EN.Certificate.SharedKeys.v14344, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 320), mark7, mark320, template62, [
       (EN.Certificate.SharedKeys.v14367, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 322), mark7, mark322, template62, [
       (EN.Certificate.SharedKeys.v14349, maskMove123)]⟩,
     ⟨(blockIndex 7), (blockIndex 323), mark7, mark323, template62, [
       (EN.Certificate.SharedKeys.v14373, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 324), mark7, mark324, template62, [
       (EN.Certificate.SharedKeys.v14354, maskMove124)]⟩,
     ⟨(blockIndex 7), (blockIndex 326), mark7, mark326, template62, [
       (EN.Certificate.SharedKeys.v14360, maskMove118)]⟩,
     ⟨(blockIndex 7), (blockIndex 327), mark7, mark327, template63, [
       (EN.Certificate.SharedKeys.v14424, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 328), mark7, mark328, template63, [
       (EN.Certificate.SharedKeys.v14430, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 330), mark7, mark330, template63, [
       (EN.Certificate.SharedKeys.v14436, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 331), mark7, mark331, template63, [
       (EN.Certificate.SharedKeys.v14408, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 332), mark7, mark332, template63, [
       (EN.Certificate.SharedKeys.v14459, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 334), mark7, mark334, template63, [
       (EN.Certificate.SharedKeys.v14441, maskMove133)]⟩,
     ⟨(blockIndex 7), (blockIndex 335), mark7, mark335, template63, [
       (EN.Certificate.SharedKeys.v14465, maskMove128)]⟩,
     ⟨(blockIndex 7), (blockIndex 336), mark7, mark336, template63, [
       (EN.Certificate.SharedKeys.v14446, maskMove134)]⟩,
     ⟨(blockIndex 7), (blockIndex 338), mark7, mark338, template63, [
       (EN.Certificate.SharedKeys.v14452, maskMove128)]⟩,
     ⟨(blockIndex 8), (blockIndex 8), mark8, mark8, template64, [
       (EN.Certificate.SharedKeys.v16166, maskMove138), (EN.Certificate.SharedKeys.v21739,
       maskMove680)]⟩,
     ⟨(blockIndex 8), (blockIndex 10), mark8, mark10, template64, [
       (EN.Certificate.SharedKeys.v16167, maskMove138), (EN.Certificate.SharedKeys.v21740,
       maskMove680)]⟩,
     ⟨(blockIndex 8), (blockIndex 13), mark8, mark13, template65, [
       (EN.Certificate.SharedKeys.v04657, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 14), mark8, mark14, template64, [
       (EN.Certificate.SharedKeys.v16168, maskMove138), (EN.Certificate.SharedKeys.v21741,
       maskMove680)]⟩,
     ⟨(blockIndex 8), (blockIndex 15), mark8, mark15, template64, [
       (EN.Certificate.SharedKeys.v16168, maskMove141), (EN.Certificate.SharedKeys.v21734,
       maskMove681)]⟩,
     ⟨(blockIndex 8), (blockIndex 16), mark8, mark16, template65, [
       (EN.Certificate.SharedKeys.v04663, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 17), mark8, mark17, template64, [
       (EN.Certificate.SharedKeys.v16169, maskMove138), (EN.Certificate.SharedKeys.v21743,
       maskMove680)]⟩,
     ⟨(blockIndex 8), (blockIndex 20), mark8, mark20, template65, [
       (EN.Certificate.SharedKeys.v04668, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 21), mark8, mark21, template64, [
       (EN.Certificate.SharedKeys.v16170, maskMove138), (EN.Certificate.SharedKeys.v21744,
       maskMove680)]⟩,
     ⟨(blockIndex 8), (blockIndex 22), mark8, mark22, template66, [
       (EN.Certificate.SharedKeys.v04645, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 23), mark8, mark23, template67, [
       (EN.Certificate.SharedKeys.v16485, maskMove143), (EN.Certificate.SharedKeys.v22396,
       maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 24), mark8, mark24, template66, [
       (EN.Certificate.SharedKeys.v04650, maskMove9)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 25), mark8, mark25, template67, [
      (EN.Certificate.SharedKeys.v16486, maskMove143), (EN.Certificate.SharedKeys.v22397,
      maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 28), mark8, mark28, template66, [
       (EN.Certificate.SharedKeys.v04656, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 29), mark8, mark29, template67, [
       (EN.Certificate.SharedKeys.v16487, maskMove143), (EN.Certificate.SharedKeys.v22399,
       maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 30), mark8, mark30, template66, [
       (EN.Certificate.SharedKeys.v04662, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 31), mark8, mark31, template67, [
       (EN.Certificate.SharedKeys.v16488, maskMove143), (EN.Certificate.SharedKeys.v22402,
       maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 34), mark8, mark34, template67, [
       (EN.Certificate.SharedKeys.v16489, maskMove143), (EN.Certificate.SharedKeys.v22400,
       maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 35), mark8, mark35, template66, [
       (EN.Certificate.SharedKeys.v04667, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 36), mark8, mark36, template67, [
       (EN.Certificate.SharedKeys.v16490, maskMove143), (EN.Certificate.SharedKeys.v22403,
       maskMove682)]⟩,
     ⟨(blockIndex 8), (blockIndex 37), mark8, mark37, template68, [
       (EN.Certificate.SharedKeys.v16641, maskMove146), (EN.Certificate.SharedKeys.v22444,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 38), mark8, mark38, template68, [
       (EN.Certificate.SharedKeys.v16642, maskMove146), (EN.Certificate.SharedKeys.v22445,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 40), mark8, mark40, template68, [
       (EN.Certificate.SharedKeys.v16644, maskMove146), (EN.Certificate.SharedKeys.v22447,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 41), mark8, mark41, template68, [
       (EN.Certificate.SharedKeys.v16643, maskMove146), (EN.Certificate.SharedKeys.v22436,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 42), mark8, mark42, template68, [
       (EN.Certificate.SharedKeys.v16645, maskMove146), (EN.Certificate.SharedKeys.v22450,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 44), mark8, mark44, template68, [
       (EN.Certificate.SharedKeys.v16646, maskMove146), (EN.Certificate.SharedKeys.v22448,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 45), mark8, mark45, template68, [
       (EN.Certificate.SharedKeys.v16647, maskMove146), (EN.Certificate.SharedKeys.v22451,
       maskMove684)]⟩,
     ⟨(blockIndex 8), (blockIndex 46), mark8, mark46, template69, [
       (EN.Certificate.SharedKeys.v04644, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 47), mark8, mark47, template70, [
       (EN.Certificate.SharedKeys.v16491, maskMove157), (EN.Certificate.SharedKeys.v22404,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 48), mark8, mark48, template69, [
       (EN.Certificate.SharedKeys.v04650, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 49), mark8, mark49, template70, [
       (EN.Certificate.SharedKeys.v16486, maskMove157), (EN.Certificate.SharedKeys.v22397,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 50), mark8, mark50, template69, [
       (EN.Certificate.SharedKeys.v04649, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 51), mark8, mark51, template70, [
       (EN.Certificate.SharedKeys.v16492, maskMove157), (EN.Certificate.SharedKeys.v22405,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 52), mark8, mark52, template69, [
       (EN.Certificate.SharedKeys.v04655, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 53), mark8, mark53, template70, [
       (EN.Certificate.SharedKeys.v16493, maskMove157), (EN.Certificate.SharedKeys.v22407,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 54), mark8, mark54, template69, [
       (EN.Certificate.SharedKeys.v04661, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 55), mark8, mark55, template70, [
       (EN.Certificate.SharedKeys.v16494, maskMove157), (EN.Certificate.SharedKeys.v22410,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 56), mark8, mark56, template69, [
       (EN.Certificate.SharedKeys.v04660, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 57), mark8, mark57, template70, [
       (EN.Certificate.SharedKeys.v16497, maskMove157), (EN.Certificate.SharedKeys.v22412,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 58), mark8, mark58, template69, [
       (EN.Certificate.SharedKeys.v04666, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 59), mark8, mark59, template70, [
       (EN.Certificate.SharedKeys.v16495, maskMove157), (EN.Certificate.SharedKeys.v22411,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 60), mark8, mark60, template70, [
       (EN.Certificate.SharedKeys.v16496, maskMove157), (EN.Certificate.SharedKeys.v22408,
       maskMove694)]⟩,
     ⟨(blockIndex 8), (blockIndex 61), mark8, mark61, template71, [
       (EN.Certificate.SharedKeys.v16648, maskMove158), (EN.Certificate.SharedKeys.v22452,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 62), mark8, mark62, template71, [
       (EN.Certificate.SharedKeys.v16642, maskMove158), (EN.Certificate.SharedKeys.v22445,
       maskMove695)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 63), mark8, mark63, template71, [
      (EN.Certificate.SharedKeys.v16649, maskMove158), (EN.Certificate.SharedKeys.v22453,
      maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 64), mark8, mark64, template71, [
       (EN.Certificate.SharedKeys.v16651, maskMove158), (EN.Certificate.SharedKeys.v22455,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 65), mark8, mark65, template71, [
       (EN.Certificate.SharedKeys.v16650, maskMove158), (EN.Certificate.SharedKeys.v22437,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 66), mark8, mark66, template71, [
       (EN.Certificate.SharedKeys.v16652, maskMove158), (EN.Certificate.SharedKeys.v22458,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 67), mark8, mark67, template71, [
       (EN.Certificate.SharedKeys.v16655, maskMove158), (EN.Certificate.SharedKeys.v22460,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 68), mark8, mark68, template71, [
       (EN.Certificate.SharedKeys.v16653, maskMove158), (EN.Certificate.SharedKeys.v22459,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 69), mark8, mark69, template71, [
       (EN.Certificate.SharedKeys.v16654, maskMove158), (EN.Certificate.SharedKeys.v22456,
       maskMove695)]⟩,
     ⟨(blockIndex 8), (blockIndex 70), mark8, mark70, template72, [
       (EN.Certificate.SharedKeys.v17823, maskMove168), (EN.Certificate.SharedKeys.v23076,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 71), mark8, mark71, template72, [
       (EN.Certificate.SharedKeys.v17824, maskMove168), (EN.Certificate.SharedKeys.v23077,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 72), mark8, mark72, template72, [
       (EN.Certificate.SharedKeys.v17825, maskMove168), (EN.Certificate.SharedKeys.v23078,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 73), mark8, mark73, template72, [
       (EN.Certificate.SharedKeys.v17826, maskMove168), (EN.Certificate.SharedKeys.v23080,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 74), mark8, mark74, template72, [
       (EN.Certificate.SharedKeys.v17827, maskMove168), (EN.Certificate.SharedKeys.v23084,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 75), mark8, mark75, template72, [
       (EN.Certificate.SharedKeys.v17828, maskMove168), (EN.Certificate.SharedKeys.v23085,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 76), mark8, mark76, template72, [
       (EN.Certificate.SharedKeys.v17829, maskMove168), (EN.Certificate.SharedKeys.v23081,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 77), mark8, mark77, template72, [
       (EN.Certificate.SharedKeys.v17830, maskMove168), (EN.Certificate.SharedKeys.v23086,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 78), mark8, mark78, template72, [
       (EN.Certificate.SharedKeys.v17831, maskMove168), (EN.Certificate.SharedKeys.v23082,
       maskMove701)]⟩,
     ⟨(blockIndex 8), (blockIndex 79), mark8, mark79, template73, [
       (EN.Certificate.SharedKeys.v17895, maskMove170), (EN.Certificate.SharedKeys.v23127,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 80), mark8, mark80, template73, [
       (EN.Certificate.SharedKeys.v17896, maskMove170), (EN.Certificate.SharedKeys.v23128,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 81), mark8, mark81, template73, [
       (EN.Certificate.SharedKeys.v17897, maskMove170), (EN.Certificate.SharedKeys.v23129,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 82), mark8, mark82, template73, [
       (EN.Certificate.SharedKeys.v17898, maskMove170), (EN.Certificate.SharedKeys.v23131,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 83), mark8, mark83, template73, [
       (EN.Certificate.SharedKeys.v17897, maskMove172), (EN.Certificate.SharedKeys.v23119,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 84), mark8, mark84, template73, [
       (EN.Certificate.SharedKeys.v17899, maskMove170), (EN.Certificate.SharedKeys.v23135,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 85), mark8, mark85, template73, [
       (EN.Certificate.SharedKeys.v17900, maskMove170), (EN.Certificate.SharedKeys.v23136,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 86), mark8, mark86, template73, [
       (EN.Certificate.SharedKeys.v17900, maskMove172), (EN.Certificate.SharedKeys.v23132,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 87), mark8, mark87, template73, [
       (EN.Certificate.SharedKeys.v17901, maskMove170), (EN.Certificate.SharedKeys.v23137,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 88), mark8, mark88, template73, [
       (EN.Certificate.SharedKeys.v17901, maskMove172), (EN.Certificate.SharedKeys.v23133,
       maskMove702)]⟩,
     ⟨(blockIndex 8), (blockIndex 132), mark8, mark132, template74, [
       (EN.Certificate.SharedKeys.v17832, maskMove221), (EN.Certificate.SharedKeys.v23087,
       maskMove742)]⟩,
     ⟨(blockIndex 8), (blockIndex 133), mark8, mark133, template74, [
       (EN.Certificate.SharedKeys.v17825, maskMove221), (EN.Certificate.SharedKeys.v23078,
       maskMove742)]⟩,
     ⟨(blockIndex 8), (blockIndex 135), mark8, mark135, template74, [
       (EN.Certificate.SharedKeys.v17833, maskMove221), (EN.Certificate.SharedKeys.v23089,
       maskMove742)]⟩,
     ⟨(blockIndex 8), (blockIndex 136), mark8, mark136, template74, [
       (EN.Certificate.SharedKeys.v17835, maskMove221), (EN.Certificate.SharedKeys.v23093,
       maskMove742)]⟩,
     ⟨(blockIndex 8), (blockIndex 138), mark8, mark138, template74, [
       (EN.Certificate.SharedKeys.v17834, maskMove221), (EN.Certificate.SharedKeys.v23092,
       maskMove742)]⟩,
     ⟨(blockIndex 8), (blockIndex 139), mark8, mark139, template74, [
       (EN.Certificate.SharedKeys.v17836, maskMove221), (EN.Certificate.SharedKeys.v23090,
       maskMove742)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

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
    [⟨(blockIndex 8), (blockIndex 141), mark8, mark141, template75, [
      (EN.Certificate.SharedKeys.v17902, maskMove222), (EN.Certificate.SharedKeys.v23138,
      maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 142), mark8, mark142, template75, [
       (EN.Certificate.SharedKeys.v17897, maskMove222), (EN.Certificate.SharedKeys.v23129,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 144), mark8, mark144, template75, [
       (EN.Certificate.SharedKeys.v17904, maskMove222), (EN.Certificate.SharedKeys.v23140,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 145), mark8, mark145, template75, [
       (EN.Certificate.SharedKeys.v17903, maskMove222), (EN.Certificate.SharedKeys.v23120,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 146), mark8, mark146, template75, [
       (EN.Certificate.SharedKeys.v17906, maskMove222), (EN.Certificate.SharedKeys.v23144,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 148), mark8, mark148, template75, [
       (EN.Certificate.SharedKeys.v17905, maskMove222), (EN.Certificate.SharedKeys.v23143,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 149), mark8, mark149, template75, [
       (EN.Certificate.SharedKeys.v17907, maskMove222), (EN.Certificate.SharedKeys.v23141,
       maskMove743)]⟩,
     ⟨(blockIndex 8), (blockIndex 151), mark8, mark151, template76, [
       (EN.Certificate.SharedKeys.v21593, maskMove232), (EN.Certificate.SharedKeys.v23421,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 152), mark8, mark152, template76, [
       (EN.Certificate.SharedKeys.v21594, maskMove232), (EN.Certificate.SharedKeys.v23422,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 154), mark8, mark154, template76, [
       (EN.Certificate.SharedKeys.v21595, maskMove232), (EN.Certificate.SharedKeys.v23424,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 155), mark8, mark155, template76, [
       (EN.Certificate.SharedKeys.v21596, maskMove232), (EN.Certificate.SharedKeys.v23428,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 157), mark8, mark157, template76, [
       (EN.Certificate.SharedKeys.v21597, maskMove232), (EN.Certificate.SharedKeys.v23425,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 158), mark8, mark158, template76, [
       (EN.Certificate.SharedKeys.v21598, maskMove232), (EN.Certificate.SharedKeys.v23429,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 159), mark8, mark159, template76, [
       (EN.Certificate.SharedKeys.v21599, maskMove232), (EN.Certificate.SharedKeys.v23426,
       maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 161), mark8, mark161, template77, [
       (EN.Certificate.SharedKeys.v21610, maskMove235), (EN.Certificate.SharedKeys.v23455,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 162), mark8, mark162, template77, [
       (EN.Certificate.SharedKeys.v21611, maskMove235), (EN.Certificate.SharedKeys.v23456,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 164), mark8, mark164, template77, [
       (EN.Certificate.SharedKeys.v21612, maskMove235), (EN.Certificate.SharedKeys.v23458,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 165), mark8, mark165, template77, [
       (EN.Certificate.SharedKeys.v21611, maskMove238), (EN.Certificate.SharedKeys.v23449,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 166), mark8, mark166, template77, [
       (EN.Certificate.SharedKeys.v21613, maskMove235), (EN.Certificate.SharedKeys.v23462,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 168), mark8, mark168, template77, [
       (EN.Certificate.SharedKeys.v21613, maskMove238), (EN.Certificate.SharedKeys.v23459,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 169), mark8, mark169, template77, [
       (EN.Certificate.SharedKeys.v21614, maskMove235), (EN.Certificate.SharedKeys.v23463,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 170), mark8, mark170, template77, [
       (EN.Certificate.SharedKeys.v21614, maskMove237), (EN.Certificate.SharedKeys.v23460,
       maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 172), mark8, mark172, template78, [
       (EN.Certificate.SharedKeys.v04643, maskMove7)]⟩,
     ⟨(blockIndex 8), (blockIndex 173), mark8, mark173, template79, [
       (EN.Certificate.SharedKeys.v21672, maskMove284), (EN.Certificate.SharedKeys.v23574,
       maskMove817)]⟩,
     ⟨(blockIndex 8), (blockIndex 174), mark8, mark174, template78, [
       (EN.Certificate.SharedKeys.v04648, maskMove7)]⟩,
     ⟨(blockIndex 8), (blockIndex 175), mark8, mark175, template79, [
       (EN.Certificate.SharedKeys.v21673, maskMove284), (EN.Certificate.SharedKeys.v23575,
       maskMove817)]⟩,
     ⟨(blockIndex 8), (blockIndex 178), mark8, mark178, template78, [
       (EN.Certificate.SharedKeys.v04654, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 179), mark8, mark179, template79, [
       (EN.Certificate.SharedKeys.v21668, maskMove284), (EN.Certificate.SharedKeys.v23576,
       maskMove817)]⟩,
     ⟨(blockIndex 8), (blockIndex 180), mark8, mark180, template78, [
       (EN.Certificate.SharedKeys.v04659, maskMove7)]⟩,
     ⟨(blockIndex 8), (blockIndex 181), mark8, mark181, template79, [
       (EN.Certificate.SharedKeys.v21676, maskMove284), (EN.Certificate.SharedKeys.v23578,
       maskMove817)]⟩,
     ⟨(blockIndex 8), (blockIndex 184), mark8, mark184, template78, [
       (EN.Certificate.SharedKeys.v04665, maskMove7)]⟩,
     ⟨(blockIndex 8), (blockIndex 185), mark8, mark185, template79, [
       (EN.Certificate.SharedKeys.v21677, maskMove284), (EN.Certificate.SharedKeys.v23579,
       maskMove817)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 186), mark8, mark186, template79, [
      (EN.Certificate.SharedKeys.v21675, maskMove284), (EN.Certificate.SharedKeys.v23577,
      maskMove817)]⟩,
     ⟨(blockIndex 8), (blockIndex 187), mark8, mark187, template80, [
       (EN.Certificate.SharedKeys.v21739, maskMove286), (EN.Certificate.SharedKeys.v23595,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 188), mark8, mark188, template80, [
       (EN.Certificate.SharedKeys.v21740, maskMove286), (EN.Certificate.SharedKeys.v23596,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 190), mark8, mark190, template80, [
       (EN.Certificate.SharedKeys.v21734, maskMove286), (EN.Certificate.SharedKeys.v23597,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 191), mark8, mark191, template80, [
       (EN.Certificate.SharedKeys.v21734, maskMove287), (EN.Certificate.SharedKeys.v23591,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 192), mark8, mark192, template80, [
       (EN.Certificate.SharedKeys.v21743, maskMove286), (EN.Certificate.SharedKeys.v23599,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 194), mark8, mark194, template80, [
       (EN.Certificate.SharedKeys.v21744, maskMove286), (EN.Certificate.SharedKeys.v23600,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 195), mark8, mark195, template80, [
       (EN.Certificate.SharedKeys.v21742, maskMove286), (EN.Certificate.SharedKeys.v23598,
       maskMove820)]⟩,
     ⟨(blockIndex 8), (blockIndex 196), mark8, mark196, template81, [
       (EN.Certificate.SharedKeys.v22396, maskMove299), (EN.Certificate.SharedKeys.v23837,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 197), mark8, mark197, template81, [
       (EN.Certificate.SharedKeys.v22397, maskMove299), (EN.Certificate.SharedKeys.v23838,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 199), mark8, mark199, template81, [
       (EN.Certificate.SharedKeys.v22398, maskMove299), (EN.Certificate.SharedKeys.v23839,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 200), mark8, mark200, template81, [
       (EN.Certificate.SharedKeys.v22402, maskMove299), (EN.Certificate.SharedKeys.v23842,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 202), mark8, mark202, template81, [
       (EN.Certificate.SharedKeys.v22400, maskMove299), (EN.Certificate.SharedKeys.v23840,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 203), mark8, mark203, template81, [
       (EN.Certificate.SharedKeys.v22403, maskMove299), (EN.Certificate.SharedKeys.v23843,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 204), mark8, mark204, template81, [
       (EN.Certificate.SharedKeys.v22401, maskMove299), (EN.Certificate.SharedKeys.v23841,
       maskMove832)]⟩,
     ⟨(blockIndex 8), (blockIndex 205), mark8, mark205, template82, [
       (EN.Certificate.SharedKeys.v22444, maskMove301), (EN.Certificate.SharedKeys.v23879,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 206), mark8, mark206, template82, [
       (EN.Certificate.SharedKeys.v22445, maskMove301), (EN.Certificate.SharedKeys.v23880,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 208), mark8, mark208, template82, [
       (EN.Certificate.SharedKeys.v22446, maskMove301), (EN.Certificate.SharedKeys.v23881,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 209), mark8, mark209, template82, [
       (EN.Certificate.SharedKeys.v22436, maskMove301), (EN.Certificate.SharedKeys.v23872,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 210), mark8, mark210, template82, [
       (EN.Certificate.SharedKeys.v22450, maskMove301), (EN.Certificate.SharedKeys.v23884,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 212), mark8, mark212, template82, [
       (EN.Certificate.SharedKeys.v22448, maskMove301), (EN.Certificate.SharedKeys.v23882,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 213), mark8, mark213, template82, [
       (EN.Certificate.SharedKeys.v22451, maskMove301), (EN.Certificate.SharedKeys.v23885,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 214), mark8, mark214, template82, [
       (EN.Certificate.SharedKeys.v22449, maskMove301), (EN.Certificate.SharedKeys.v23883,
       maskMove835)]⟩,
     ⟨(blockIndex 8), (blockIndex 215), mark8, mark215, template83, [
       (EN.Certificate.SharedKeys.v22404, maskMove335), (EN.Certificate.SharedKeys.v23844,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 216), mark8, mark216, template83, [
       (EN.Certificate.SharedKeys.v22397, maskMove335), (EN.Certificate.SharedKeys.v23838,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 217), mark8, mark217, template83, [
       (EN.Certificate.SharedKeys.v22405, maskMove335), (EN.Certificate.SharedKeys.v23845,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 218), mark8, mark218, template83, [
       (EN.Certificate.SharedKeys.v22406, maskMove335), (EN.Certificate.SharedKeys.v23846,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 219), mark8, mark219, template83, [
       (EN.Certificate.SharedKeys.v22410, maskMove335), (EN.Certificate.SharedKeys.v23849,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 220), mark8, mark220, template83, [
       (EN.Certificate.SharedKeys.v22412, maskMove335), (EN.Certificate.SharedKeys.v23851,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 221), mark8, mark221, template83, [
       (EN.Certificate.SharedKeys.v22411, maskMove335), (EN.Certificate.SharedKeys.v23850,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 222), mark8, mark222, template83, [
       (EN.Certificate.SharedKeys.v22408, maskMove335), (EN.Certificate.SharedKeys.v23847,
       maskMove859)]⟩,
     ⟨(blockIndex 8), (blockIndex 223), mark8, mark223, template83, [
       (EN.Certificate.SharedKeys.v22409, maskMove335), (EN.Certificate.SharedKeys.v23848,
       maskMove859)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 224), mark8, mark224, template84, [
      (EN.Certificate.SharedKeys.v22452, maskMove336), (EN.Certificate.SharedKeys.v23886,
      maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 225), mark8, mark225, template84, [
       (EN.Certificate.SharedKeys.v22445, maskMove336), (EN.Certificate.SharedKeys.v23880,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 226), mark8, mark226, template84, [
       (EN.Certificate.SharedKeys.v22453, maskMove336), (EN.Certificate.SharedKeys.v23887,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 227), mark8, mark227, template84, [
       (EN.Certificate.SharedKeys.v22454, maskMove336), (EN.Certificate.SharedKeys.v23888,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 228), mark8, mark228, template84, [
       (EN.Certificate.SharedKeys.v22437, maskMove336), (EN.Certificate.SharedKeys.v23873,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 229), mark8, mark229, template84, [
       (EN.Certificate.SharedKeys.v22458, maskMove336), (EN.Certificate.SharedKeys.v23891,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 230), mark8, mark230, template84, [
       (EN.Certificate.SharedKeys.v22460, maskMove336), (EN.Certificate.SharedKeys.v23893,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 231), mark8, mark231, template84, [
       (EN.Certificate.SharedKeys.v22459, maskMove336), (EN.Certificate.SharedKeys.v23892,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 232), mark8, mark232, template84, [
       (EN.Certificate.SharedKeys.v22456, maskMove336), (EN.Certificate.SharedKeys.v23889,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 233), mark8, mark233, template84, [
       (EN.Certificate.SharedKeys.v22457, maskMove336), (EN.Certificate.SharedKeys.v23890,
       maskMove860)]⟩,
     ⟨(blockIndex 8), (blockIndex 234), mark8, mark234, template85, [
       (EN.Certificate.SharedKeys.v23076, maskMove342), (EN.Certificate.SharedKeys.v24016,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 235), mark8, mark235, template85, [
       (EN.Certificate.SharedKeys.v23077, maskMove342), (EN.Certificate.SharedKeys.v24017,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 236), mark8, mark236, template85, [
       (EN.Certificate.SharedKeys.v23078, maskMove342), (EN.Certificate.SharedKeys.v24018,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 237), mark8, mark237, template85, [
       (EN.Certificate.SharedKeys.v23079, maskMove342), (EN.Certificate.SharedKeys.v24019,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 238), mark8, mark238, template85, [
       (EN.Certificate.SharedKeys.v23084, maskMove342), (EN.Certificate.SharedKeys.v24023,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 239), mark8, mark239, template85, [
       (EN.Certificate.SharedKeys.v23085, maskMove342), (EN.Certificate.SharedKeys.v24024,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 240), mark8, mark240, template85, [
       (EN.Certificate.SharedKeys.v23081, maskMove342), (EN.Certificate.SharedKeys.v24020,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 241), mark8, mark241, template85, [
       (EN.Certificate.SharedKeys.v23086, maskMove342), (EN.Certificate.SharedKeys.v24025,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 242), mark8, mark242, template85, [
       (EN.Certificate.SharedKeys.v23082, maskMove342), (EN.Certificate.SharedKeys.v24021,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 243), mark8, mark243, template85, [
       (EN.Certificate.SharedKeys.v23083, maskMove342), (EN.Certificate.SharedKeys.v24022,
       maskMove866)]⟩,
     ⟨(blockIndex 8), (blockIndex 244), mark8, mark244, template86, [
       (EN.Certificate.SharedKeys.v23127, maskMove343), (EN.Certificate.SharedKeys.v24061,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 245), mark8, mark245, template86, [
       (EN.Certificate.SharedKeys.v23128, maskMove343), (EN.Certificate.SharedKeys.v24062,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 246), mark8, mark246, template86, [
       (EN.Certificate.SharedKeys.v23129, maskMove343), (EN.Certificate.SharedKeys.v24063,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 247), mark8, mark247, template86, [
       (EN.Certificate.SharedKeys.v23130, maskMove343), (EN.Certificate.SharedKeys.v24064,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 248), mark8, mark248, template86, [
       (EN.Certificate.SharedKeys.v23119, maskMove343), (EN.Certificate.SharedKeys.v24054,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 249), mark8, mark249, template86, [
       (EN.Certificate.SharedKeys.v23135, maskMove343), (EN.Certificate.SharedKeys.v24068,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 250), mark8, mark250, template86, [
       (EN.Certificate.SharedKeys.v23136, maskMove343), (EN.Certificate.SharedKeys.v24069,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 251), mark8, mark251, template86, [
       (EN.Certificate.SharedKeys.v23132, maskMove343), (EN.Certificate.SharedKeys.v24065,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 252), mark8, mark252, template86, [
       (EN.Certificate.SharedKeys.v23137, maskMove343), (EN.Certificate.SharedKeys.v24070,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 253), mark8, mark253, template86, [
       (EN.Certificate.SharedKeys.v23133, maskMove343), (EN.Certificate.SharedKeys.v24066,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 254), mark8, mark254, template86, [
       (EN.Certificate.SharedKeys.v23134, maskMove343), (EN.Certificate.SharedKeys.v24067,
       maskMove868)]⟩,
     ⟨(blockIndex 8), (blockIndex 295), mark8, mark295, template87, [
       (EN.Certificate.SharedKeys.v23087, maskMove457), (EN.Certificate.SharedKeys.v24026,
       maskMove975)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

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
    [⟨(blockIndex 8), (blockIndex 296), mark8, mark296, template87, [
      (EN.Certificate.SharedKeys.v23078, maskMove457), (EN.Certificate.SharedKeys.v24018,
      maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 298), mark8, mark298, template87, [
       (EN.Certificate.SharedKeys.v23088, maskMove457), (EN.Certificate.SharedKeys.v24027,
       maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 299), mark8, mark299, template87, [
       (EN.Certificate.SharedKeys.v23093, maskMove457), (EN.Certificate.SharedKeys.v24031,
       maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 301), mark8, mark301, template87, [
       (EN.Certificate.SharedKeys.v23092, maskMove457), (EN.Certificate.SharedKeys.v24030,
       maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 302), mark8, mark302, template87, [
       (EN.Certificate.SharedKeys.v23090, maskMove457), (EN.Certificate.SharedKeys.v24028,
       maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 304), mark8, mark304, template87, [
       (EN.Certificate.SharedKeys.v23091, maskMove457), (EN.Certificate.SharedKeys.v24029,
       maskMove975)]⟩,
     ⟨(blockIndex 8), (blockIndex 305), mark8, mark305, template88, [
       (EN.Certificate.SharedKeys.v23138, maskMove458), (EN.Certificate.SharedKeys.v24071,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 306), mark8, mark306, template88, [
       (EN.Certificate.SharedKeys.v23129, maskMove458), (EN.Certificate.SharedKeys.v24063,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 308), mark8, mark308, template88, [
       (EN.Certificate.SharedKeys.v23139, maskMove458), (EN.Certificate.SharedKeys.v24072,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 309), mark8, mark309, template88, [
       (EN.Certificate.SharedKeys.v23120, maskMove458), (EN.Certificate.SharedKeys.v24055,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 310), mark8, mark310, template88, [
       (EN.Certificate.SharedKeys.v23144, maskMove458), (EN.Certificate.SharedKeys.v24076,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 312), mark8, mark312, template88, [
       (EN.Certificate.SharedKeys.v23143, maskMove458), (EN.Certificate.SharedKeys.v24075,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 313), mark8, mark313, template88, [
       (EN.Certificate.SharedKeys.v23141, maskMove458), (EN.Certificate.SharedKeys.v24073,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 315), mark8, mark315, template88, [
       (EN.Certificate.SharedKeys.v23142, maskMove458), (EN.Certificate.SharedKeys.v24074,
       maskMove976)]⟩,
     ⟨(blockIndex 8), (blockIndex 316), mark8, mark316, template89, [
       (EN.Certificate.SharedKeys.v23421, maskMove468), (EN.Certificate.SharedKeys.v24098,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 317), mark8, mark317, template89, [
       (EN.Certificate.SharedKeys.v23422, maskMove468), (EN.Certificate.SharedKeys.v24099,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 319), mark8, mark319, template89, [
       (EN.Certificate.SharedKeys.v23423, maskMove468), (EN.Certificate.SharedKeys.v24100,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 320), mark8, mark320, template89, [
       (EN.Certificate.SharedKeys.v23428, maskMove468), (EN.Certificate.SharedKeys.v24104,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 322), mark8, mark322, template89, [
       (EN.Certificate.SharedKeys.v23425, maskMove468), (EN.Certificate.SharedKeys.v24101,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 323), mark8, mark323, template89, [
       (EN.Certificate.SharedKeys.v23429, maskMove468), (EN.Certificate.SharedKeys.v24105,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 324), mark8, mark324, template89, [
       (EN.Certificate.SharedKeys.v23426, maskMove468), (EN.Certificate.SharedKeys.v24102,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 326), mark8, mark326, template89, [
       (EN.Certificate.SharedKeys.v23427, maskMove468), (EN.Certificate.SharedKeys.v24103,
       maskMove987)]⟩,
     ⟨(blockIndex 8), (blockIndex 327), mark8, mark327, template90, [
       (EN.Certificate.SharedKeys.v23455, maskMove470), (EN.Certificate.SharedKeys.v24117,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 328), mark8, mark328, template90, [
       (EN.Certificate.SharedKeys.v23456, maskMove470), (EN.Certificate.SharedKeys.v24118,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 330), mark8, mark330, template90, [
       (EN.Certificate.SharedKeys.v23457, maskMove470), (EN.Certificate.SharedKeys.v24119,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 331), mark8, mark331, template90, [
       (EN.Certificate.SharedKeys.v23449, maskMove470), (EN.Certificate.SharedKeys.v24114,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 332), mark8, mark332, template90, [
       (EN.Certificate.SharedKeys.v23462, maskMove470), (EN.Certificate.SharedKeys.v24123,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 334), mark8, mark334, template90, [
       (EN.Certificate.SharedKeys.v23459, maskMove470), (EN.Certificate.SharedKeys.v24120,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 335), mark8, mark335, template90, [
       (EN.Certificate.SharedKeys.v23463, maskMove470), (EN.Certificate.SharedKeys.v24124,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 336), mark8, mark336, template90, [
       (EN.Certificate.SharedKeys.v23460, maskMove470), (EN.Certificate.SharedKeys.v24121,
       maskMove993)]⟩,
     ⟨(blockIndex 8), (blockIndex 338), mark8, mark338, template90, [
       (EN.Certificate.SharedKeys.v23461, maskMove470), (EN.Certificate.SharedKeys.v24122,
       maskMove993)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), mark13, mark13, template37, [
       (EN.Certificate.SharedKeys.v02371, maskMove0)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 14), mark13, mark14, template38, [
      (EN.Certificate.SharedKeys.v04673, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), mark13, mark15, template38, [
       (EN.Certificate.SharedKeys.v04677, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), mark13, mark16, template37, [
       (EN.Certificate.SharedKeys.v02387, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 17), mark13, mark17, template38, [
       (EN.Certificate.SharedKeys.v04683, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), mark13, mark22, template39, [
       (EN.Certificate.SharedKeys.v02322, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 23), mark13, mark23, template40, [
       (EN.Certificate.SharedKeys.v05900, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), mark13, mark24, template39, [
       (EN.Certificate.SharedKeys.v02321, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), mark13, mark25, template40, [
       (EN.Certificate.SharedKeys.v05924, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), mark13, mark28, template39, [
       (EN.Certificate.SharedKeys.v02370, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), mark13, mark29, template40, [
       (EN.Certificate.SharedKeys.v05953, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), mark13, mark30, template39, [
       (EN.Certificate.SharedKeys.v02386, maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), mark13, mark31, template40, [
       (EN.Certificate.SharedKeys.v05939, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 34), mark13, mark34, template40, [
       (EN.Certificate.SharedKeys.v05957, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), mark13, mark35, template39, [
       (EN.Certificate.SharedKeys.v02385, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), mark13, mark36, template40, [
       (EN.Certificate.SharedKeys.v05963, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), mark13, mark37, template41, [
       (EN.Certificate.SharedKeys.v06835, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 38), mark13, mark38, template41, [
       (EN.Certificate.SharedKeys.v06881, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 40), mark13, mark40, template41, [
       (EN.Certificate.SharedKeys.v06946, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 41), mark13, mark41, template41, [
       (EN.Certificate.SharedKeys.v06921, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 42), mark13, mark42, template41, [
       (EN.Certificate.SharedKeys.v06953, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 44), mark13, mark44, template41, [
       (EN.Certificate.SharedKeys.v06959, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 45), mark13, mark45, template41, [
       (EN.Certificate.SharedKeys.v06965, maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), mark13, mark70, template45, [
       (EN.Certificate.SharedKeys.v08934, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), mark13, mark72, template45, [
       (EN.Certificate.SharedKeys.v08981, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), mark13, mark73, template45, [
       (EN.Certificate.SharedKeys.v09007, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), mark13, mark74, template45, [
       (EN.Certificate.SharedKeys.v09013, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), mark13, mark75, template45, [
       (EN.Certificate.SharedKeys.v09020, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), mark13, mark76, template45, [
       (EN.Certificate.SharedKeys.v09027, maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), mark13, mark79, template46, [
       (EN.Certificate.SharedKeys.v09381, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), mark13, mark81, template46, [
       (EN.Certificate.SharedKeys.v09418, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), mark13, mark82, template46, [
       (EN.Certificate.SharedKeys.v09443, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), mark13, mark83, template46, [
       (EN.Certificate.SharedKeys.v09418, maskMove32)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 84), mark13, mark84, template46, [
      (EN.Certificate.SharedKeys.v09448, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), mark13, mark85, template46, [
       (EN.Certificate.SharedKeys.v09455, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), mark13, mark86, template46, [
       (EN.Certificate.SharedKeys.v09455, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 151), mark13, mark151, template49, [
       (EN.Certificate.SharedKeys.v12154, maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 154), mark13, mark154, template49, [
       (EN.Certificate.SharedKeys.v12185, maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 155), mark13, mark155, template49, [
       (EN.Certificate.SharedKeys.v12191, maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 157), mark13, mark157, template49, [
       (EN.Certificate.SharedKeys.v12197, maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 161), mark13, mark161, template50, [
       (EN.Certificate.SharedKeys.v12249, maskMove58)]⟩,
     ⟨(blockIndex 13), (blockIndex 164), mark13, mark164, template50, [
       (EN.Certificate.SharedKeys.v12265, maskMove58)]⟩,
     ⟨(blockIndex 13), (blockIndex 165), mark13, mark165, template50, [
       (EN.Certificate.SharedKeys.v12249, maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 166), mark13, mark166, template50, [
       (EN.Certificate.SharedKeys.v12270, maskMove58)]⟩,
     ⟨(blockIndex 13), (blockIndex 168), mark13, mark168, template50, [
       (EN.Certificate.SharedKeys.v12270, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 172), mark13, mark172, template51, [
       (EN.Certificate.SharedKeys.v02320, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 173), mark13, mark173, template52, [
       (EN.Certificate.SharedKeys.v11957, maskMove74)]⟩,
     ⟨(blockIndex 13), (blockIndex 178), mark13, mark178, template51, [
       (EN.Certificate.SharedKeys.v02369, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 179), mark13, mark179, template52, [
       (EN.Certificate.SharedKeys.v11946, maskMove74)]⟩,
     ⟨(blockIndex 13), (blockIndex 180), mark13, mark180, template51, [
       (EN.Certificate.SharedKeys.v02384, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 181), mark13, mark181, template52, [
       (EN.Certificate.SharedKeys.v11963, maskMove74)]⟩,
     ⟨(blockIndex 13), (blockIndex 186), mark13, mark186, template52, [
       (EN.Certificate.SharedKeys.v11951, maskMove74)]⟩,
     ⟨(blockIndex 13), (blockIndex 187), mark13, mark187, template53, [
       (EN.Certificate.SharedKeys.v12455, maskMove79)]⟩,
     ⟨(blockIndex 13), (blockIndex 190), mark13, mark190, template53, [
       (EN.Certificate.SharedKeys.v12449, maskMove79)]⟩,
     ⟨(blockIndex 13), (blockIndex 191), mark13, mark191, template53, [
       (EN.Certificate.SharedKeys.v12459, maskMove79)]⟩,
     ⟨(blockIndex 13), (blockIndex 192), mark13, mark192, template53, [
       (EN.Certificate.SharedKeys.v12470, maskMove79)]⟩,
     ⟨(blockIndex 13), (blockIndex 195), mark13, mark195, template53, [
       (EN.Certificate.SharedKeys.v12464, maskMove79)]⟩,
     ⟨(blockIndex 13), (blockIndex 196), mark13, mark196, template54, [
       (EN.Certificate.SharedKeys.v13046, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 197), mark13, mark197, template54, [
       (EN.Certificate.SharedKeys.v13074, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 199), mark13, mark199, template54, [
       (EN.Certificate.SharedKeys.v13110, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 200), mark13, mark200, template54, [
       (EN.Certificate.SharedKeys.v13079, maskMove91)]⟩,
     ⟨(blockIndex 13), (blockIndex 202), mark13, mark202, template54, [
       (EN.Certificate.SharedKeys.v13114, maskMove91)]⟩,
     ⟨(blockIndex 13), (blockIndex 203), mark13, mark203, template54, [
       (EN.Certificate.SharedKeys.v13126, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 204), mark13, mark204, template54, [
       (EN.Certificate.SharedKeys.v13120, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 205), mark13, mark205, template55, [
       (EN.Certificate.SharedKeys.v13207, maskMove92)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 206), mark13, mark206, template55, [
      (EN.Certificate.SharedKeys.v13252, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 208), mark13, mark208, template55, [
       (EN.Certificate.SharedKeys.v13293, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 209), mark13, mark209, template55, [
       (EN.Certificate.SharedKeys.v13163, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 210), mark13, mark210, template55, [
       (EN.Certificate.SharedKeys.v13312, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 212), mark13, mark212, template55, [
       (EN.Certificate.SharedKeys.v13299, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 213), mark13, mark213, template55, [
       (EN.Certificate.SharedKeys.v13318, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 214), mark13, mark214, template55, [
       (EN.Certificate.SharedKeys.v13305, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 234), mark13, mark234, template58, [
       (EN.Certificate.SharedKeys.v13852, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 236), mark13, mark236, template58, [
       (EN.Certificate.SharedKeys.v13906, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 237), mark13, mark237, template58, [
       (EN.Certificate.SharedKeys.v13938, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 238), mark13, mark238, template58, [
       (EN.Certificate.SharedKeys.v13957, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 239), mark13, mark239, template58, [
       (EN.Certificate.SharedKeys.v13964, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 240), mark13, mark240, template58, [
       (EN.Certificate.SharedKeys.v13945, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 243), mark13, mark243, template58, [
       (EN.Certificate.SharedKeys.v13951, maskMove100)]⟩,
     ⟨(blockIndex 13), (blockIndex 244), mark13, mark244, template59, [
       (EN.Certificate.SharedKeys.v14128, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), mark13, mark246, template59, [
       (EN.Certificate.SharedKeys.v14182, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 247), mark13, mark247, template59, [
       (EN.Certificate.SharedKeys.v14214, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 248), mark13, mark248, template59, [
       (EN.Certificate.SharedKeys.v14075, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 249), mark13, mark249, template59, [
       (EN.Certificate.SharedKeys.v14233, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), mark13, mark250, template59, [
       (EN.Certificate.SharedKeys.v14240, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 251), mark13, mark251, template59, [
       (EN.Certificate.SharedKeys.v14221, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 254), mark13, mark254, template59, [
       (EN.Certificate.SharedKeys.v14227, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 316), mark13, mark316, template62, [
       (EN.Certificate.SharedKeys.v14344, maskMove118)]⟩,
     ⟨(blockIndex 13), (blockIndex 319), mark13, mark319, template62, [
       (EN.Certificate.SharedKeys.v14378, maskMove118)]⟩,
     ⟨(blockIndex 13), (blockIndex 320), mark13, mark320, template62, [
       (EN.Certificate.SharedKeys.v14388, maskMove118)]⟩,
     ⟨(blockIndex 13), (blockIndex 322), mark13, mark322, template62, [
       (EN.Certificate.SharedKeys.v14359, maskMove123)]⟩,
     ⟨(blockIndex 13), (blockIndex 326), mark13, mark326, template62, [
       (EN.Certificate.SharedKeys.v14382, maskMove123)]⟩,
     ⟨(blockIndex 13), (blockIndex 327), mark13, mark327, template63, [
       (EN.Certificate.SharedKeys.v14436, maskMove128)]⟩,
     ⟨(blockIndex 13), (blockIndex 330), mark13, mark330, template63, [
       (EN.Certificate.SharedKeys.v14470, maskMove128)]⟩,
     ⟨(blockIndex 13), (blockIndex 331), mark13, mark331, template63, [
       (EN.Certificate.SharedKeys.v14413, maskMove128)]⟩,
     ⟨(blockIndex 13), (blockIndex 332), mark13, mark332, template63, [
       (EN.Certificate.SharedKeys.v14480, maskMove128)]⟩,
     ⟨(blockIndex 13), (blockIndex 334), mark13, mark334, template63, [
       (EN.Certificate.SharedKeys.v14451, maskMove133)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10048


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 204), (blockIndex 332), mark204, mark332, template347, [
      (EN.Certificate.SharedKeys.v44487, maskMove639), (EN.Certificate.SharedKeys.v46079,
      maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 334), mark204, mark334, template347, [
       (EN.Certificate.SharedKeys.v44478, maskMove641), (EN.Certificate.SharedKeys.v46049,
       maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 335), mark204, mark335, template347, [
       (EN.Certificate.SharedKeys.v44508, maskMove639), (EN.Certificate.SharedKeys.v46088,
       maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 336), mark204, mark336, template347, [
       (EN.Certificate.SharedKeys.v44507, maskMove641), (EN.Certificate.SharedKeys.v46068,
       maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 338), mark204, mark338, template347, [
       (EN.Certificate.SharedKeys.v44500, maskMove641), (EN.Certificate.SharedKeys.v46059,
       maskMove1239)]⟩,
     ⟨(blockIndex 205), (blockIndex 205), mark205, mark205, template352, [
       (EN.Certificate.SharedKeys.v35535, maskMove556), (EN.Certificate.SharedKeys.v45011,
       maskMove1123)]⟩,
     ⟨(blockIndex 205), (blockIndex 206), mark205, mark206, template352, [
       (EN.Certificate.SharedKeys.v35537, maskMove556), (EN.Certificate.SharedKeys.v45012,
       maskMove1123)]⟩,
     ⟨(blockIndex 205), (blockIndex 208), mark205, mark208, template352, [
       (EN.Certificate.SharedKeys.v35536, maskMove556), (EN.Certificate.SharedKeys.v45014,
       maskMove1123)]⟩,
     ⟨(blockIndex 205), (blockIndex 209), mark205, mark209, template352, [
       (EN.Certificate.SharedKeys.v35538, maskMove557), (EN.Certificate.SharedKeys.v45013,
       maskMove1124)]⟩,
     ⟨(blockIndex 205), (blockIndex 210), mark205, mark210, template352, [
       (EN.Certificate.SharedKeys.v35539, maskMove556), (EN.Certificate.SharedKeys.v45015,
       maskMove1123)]⟩,
     ⟨(blockIndex 205), (blockIndex 212), mark205, mark212, template352, [
       (EN.Certificate.SharedKeys.v35540, maskMove557), (EN.Certificate.SharedKeys.v45016,
       maskMove1124)]⟩,
     ⟨(blockIndex 205), (blockIndex 213), mark205, mark213, template352, [
       (EN.Certificate.SharedKeys.v35542, maskMove556), (EN.Certificate.SharedKeys.v45017,
       maskMove1123)]⟩,
     ⟨(blockIndex 205), (blockIndex 214), mark205, mark214, template352, [
       (EN.Certificate.SharedKeys.v35541, maskMove557), (EN.Certificate.SharedKeys.v45019,
       maskMove1124)]⟩,
     ⟨(blockIndex 205), (blockIndex 224), mark205, mark224, template353, [
       (EN.Certificate.SharedKeys.v41070, maskMove566), (EN.Certificate.SharedKeys.v45262,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 225), mark205, mark225, template353, [
       (EN.Certificate.SharedKeys.v41071, maskMove566), (EN.Certificate.SharedKeys.v45263,
       maskMove1140)]⟩,
     ⟨(blockIndex 205), (blockIndex 226), mark205, mark226, template353, [
       (EN.Certificate.SharedKeys.v41075, maskMove566), (EN.Certificate.SharedKeys.v45267,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 227), mark205, mark227, template353, [
       (EN.Certificate.SharedKeys.v41072, maskMove566), (EN.Certificate.SharedKeys.v45266,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 228), mark205, mark228, template353, [
       (EN.Certificate.SharedKeys.v41073, maskMove566), (EN.Certificate.SharedKeys.v45264,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 229), mark205, mark229, template353, [
       (EN.Certificate.SharedKeys.v41076, maskMove566), (EN.Certificate.SharedKeys.v45268,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 230), mark205, mark230, template353, [
       (EN.Certificate.SharedKeys.v41078, maskMove566), (EN.Certificate.SharedKeys.v45270,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 231), mark205, mark231, template353, [
       (EN.Certificate.SharedKeys.v41080, maskMove566), (EN.Certificate.SharedKeys.v45272,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 232), mark205, mark232, template353, [
       (EN.Certificate.SharedKeys.v41079, maskMove566), (EN.Certificate.SharedKeys.v45271,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 233), mark205, mark233, template353, [
       (EN.Certificate.SharedKeys.v41081, maskMove566), (EN.Certificate.SharedKeys.v45274,
       maskMove1139)]⟩,
     ⟨(blockIndex 205), (blockIndex 234), mark205, mark234, template354, [
       (EN.Certificate.SharedKeys.v41264, maskMove573), (EN.Certificate.SharedKeys.v45456,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 235), mark205, mark235, template354, [
       (EN.Certificate.SharedKeys.v41269, maskMove573), (EN.Certificate.SharedKeys.v45457,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 236), mark205, mark236, template354, [
       (EN.Certificate.SharedKeys.v41272, maskMove573), (EN.Certificate.SharedKeys.v45460,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 237), mark205, mark237, template354, [
       (EN.Certificate.SharedKeys.v41270, maskMove573), (EN.Certificate.SharedKeys.v45459,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 238), mark205, mark238, template354, [
       (EN.Certificate.SharedKeys.v41265, maskMove573), (EN.Certificate.SharedKeys.v45461,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 239), mark205, mark239, template354, [
       (EN.Certificate.SharedKeys.v41268, maskMove573), (EN.Certificate.SharedKeys.v45464,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 240), mark205, mark240, template354, [
       (EN.Certificate.SharedKeys.v41266, maskMove573), (EN.Certificate.SharedKeys.v45462,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 241), mark205, mark241, template354, [
       (EN.Certificate.SharedKeys.v41274, maskMove573), (EN.Certificate.SharedKeys.v45466,
       maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 242), mark205, mark242, template354, [
       (EN.Certificate.SharedKeys.v41273, maskMove573), (EN.Certificate.SharedKeys.v45465,
       maskMove1152)]⟩] (by checked_rfl)

end Representatives10048

namespace Representatives10080


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 205), (blockIndex 243), mark205, mark243, template354, [
      (EN.Certificate.SharedKeys.v41275, maskMove573), (EN.Certificate.SharedKeys.v45468,
      maskMove1152)]⟩,
     ⟨(blockIndex 205), (blockIndex 244), mark205, mark244, template355, [
       (EN.Certificate.SharedKeys.v41728, maskMove575), (EN.Certificate.SharedKeys.v45561,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 245), mark205, mark245, template355, [
       (EN.Certificate.SharedKeys.v41729, maskMove575), (EN.Certificate.SharedKeys.v45562,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 246), mark205, mark246, template355, [
       (EN.Certificate.SharedKeys.v41733, maskMove575), (EN.Certificate.SharedKeys.v45566,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 247), mark205, mark247, template355, [
       (EN.Certificate.SharedKeys.v41730, maskMove575), (EN.Certificate.SharedKeys.v45565,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 248), mark205, mark248, template355, [
       (EN.Certificate.SharedKeys.v41731, maskMove575), (EN.Certificate.SharedKeys.v45563,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 249), mark205, mark249, template355, [
       (EN.Certificate.SharedKeys.v41734, maskMove575), (EN.Certificate.SharedKeys.v45567,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 250), mark205, mark250, template355, [
       (EN.Certificate.SharedKeys.v41737, maskMove575), (EN.Certificate.SharedKeys.v45570,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 251), mark205, mark251, template355, [
       (EN.Certificate.SharedKeys.v41735, maskMove575), (EN.Certificate.SharedKeys.v45568,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 252), mark205, mark252, template355, [
       (EN.Certificate.SharedKeys.v41739, maskMove575), (EN.Certificate.SharedKeys.v45572,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 253), mark205, mark253, template355, [
       (EN.Certificate.SharedKeys.v41738, maskMove575), (EN.Certificate.SharedKeys.v45571,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 254), mark205, mark254, template355, [
       (EN.Certificate.SharedKeys.v41740, maskMove575), (EN.Certificate.SharedKeys.v45574,
       maskMove1155)]⟩,
     ⟨(blockIndex 205), (blockIndex 295), mark205, mark295, template356, [
       (EN.Certificate.SharedKeys.v45625, maskMove616), (EN.Certificate.SharedKeys.v45895,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 296), mark205, mark296, template356, [
       (EN.Certificate.SharedKeys.v45627, maskMove616), (EN.Certificate.SharedKeys.v45896,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 298), mark205, mark298, template356, [
       (EN.Certificate.SharedKeys.v45626, maskMove616), (EN.Certificate.SharedKeys.v45897,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 299), mark205, mark299, template356, [
       (EN.Certificate.SharedKeys.v45629, maskMove616), (EN.Certificate.SharedKeys.v45903,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 301), mark205, mark301, template356, [
       (EN.Certificate.SharedKeys.v45634, maskMove616), (EN.Certificate.SharedKeys.v45904,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 302), mark205, mark302, template356, [
       (EN.Certificate.SharedKeys.v45633, maskMove616), (EN.Certificate.SharedKeys.v45899,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 304), mark205, mark304, template356, [
       (EN.Certificate.SharedKeys.v45631, maskMove616), (EN.Certificate.SharedKeys.v45900,
       maskMove1209)]⟩,
     ⟨(blockIndex 205), (blockIndex 305), mark205, mark305, template357, [
       (EN.Certificate.SharedKeys.v45686, maskMove620), (EN.Certificate.SharedKeys.v45979,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 306), mark205, mark306, template357, [
       (EN.Certificate.SharedKeys.v45689, maskMove620), (EN.Certificate.SharedKeys.v45980,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 308), mark205, mark308, template357, [
       (EN.Certificate.SharedKeys.v45687, maskMove620), (EN.Certificate.SharedKeys.v45981,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 309), mark205, mark309, template357, [
       (EN.Certificate.SharedKeys.v45688, maskMove620), (EN.Certificate.SharedKeys.v45958,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 310), mark205, mark310, template357, [
       (EN.Certificate.SharedKeys.v45691, maskMove620), (EN.Certificate.SharedKeys.v45987,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 312), mark205, mark312, template357, [
       (EN.Certificate.SharedKeys.v45696, maskMove620), (EN.Certificate.SharedKeys.v45988,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 313), mark205, mark313, template357, [
       (EN.Certificate.SharedKeys.v45695, maskMove620), (EN.Certificate.SharedKeys.v45983,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 315), mark205, mark315, template357, [
       (EN.Certificate.SharedKeys.v45693, maskMove620), (EN.Certificate.SharedKeys.v45984,
       maskMove1213)]⟩,
     ⟨(blockIndex 205), (blockIndex 316), mark205, mark316, template358, [
       (EN.Certificate.SharedKeys.v45812, maskMove637), (EN.Certificate.SharedKeys.v46102,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 317), mark205, mark317, template358, [
       (EN.Certificate.SharedKeys.v45817, maskMove637), (EN.Certificate.SharedKeys.v46103,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 319), mark205, mark319, template358, [
       (EN.Certificate.SharedKeys.v45816, maskMove637), (EN.Certificate.SharedKeys.v46104,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 320), mark205, mark320, template358, [
       (EN.Certificate.SharedKeys.v45814, maskMove637), (EN.Certificate.SharedKeys.v46110,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 322), mark205, mark322, template358, [
       (EN.Certificate.SharedKeys.v45813, maskMove637), (EN.Certificate.SharedKeys.v46105,
       maskMove1233)]⟩] (by checked_rfl)

end Representatives10080

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10112


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 205), (blockIndex 323), mark205, mark323, template358, [
      (EN.Certificate.SharedKeys.v45822, maskMove637), (EN.Certificate.SharedKeys.v46111,
      maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 324), mark205, mark324, template358, [
       (EN.Certificate.SharedKeys.v45821, maskMove637), (EN.Certificate.SharedKeys.v46106,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 326), mark205, mark326, template358, [
       (EN.Certificate.SharedKeys.v45819, maskMove637), (EN.Certificate.SharedKeys.v46107,
       maskMove1233)]⟩,
     ⟨(blockIndex 205), (blockIndex 327), mark205, mark327, template359, [
       (EN.Certificate.SharedKeys.v46040, maskMove642), (EN.Certificate.SharedKeys.v46161,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 328), mark205, mark328, template359, [
       (EN.Certificate.SharedKeys.v46043, maskMove642), (EN.Certificate.SharedKeys.v46162,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 330), mark205, mark330, template359, [
       (EN.Certificate.SharedKeys.v46041, maskMove642), (EN.Certificate.SharedKeys.v46163,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 331), mark205, mark331, template359, [
       (EN.Certificate.SharedKeys.v46042, maskMove642), (EN.Certificate.SharedKeys.v46142,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 332), mark205, mark332, template359, [
       (EN.Certificate.SharedKeys.v46046, maskMove642), (EN.Certificate.SharedKeys.v46169,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 334), mark205, mark334, template359, [
       (EN.Certificate.SharedKeys.v46045, maskMove642), (EN.Certificate.SharedKeys.v46164,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 335), mark205, mark335, template359, [
       (EN.Certificate.SharedKeys.v46051, maskMove642), (EN.Certificate.SharedKeys.v46170,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 336), mark205, mark336, template359, [
       (EN.Certificate.SharedKeys.v46050, maskMove642), (EN.Certificate.SharedKeys.v46165,
       maskMove1241)]⟩,
     ⟨(blockIndex 205), (blockIndex 338), mark205, mark338, template359, [
       (EN.Certificate.SharedKeys.v46048, maskMove642), (EN.Certificate.SharedKeys.v46166,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 206), mark206, mark206, template352, [
       (EN.Certificate.SharedKeys.v35550, maskMove556), (EN.Certificate.SharedKeys.v45020,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 207), mark206, mark207, template352, [
       (EN.Certificate.SharedKeys.v35551, maskMove556), (EN.Certificate.SharedKeys.v45023,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 208), mark206, mark208, template352, [
       (EN.Certificate.SharedKeys.v35544, maskMove556), (EN.Certificate.SharedKeys.v45022,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 209), mark206, mark209, template352, [
       (EN.Certificate.SharedKeys.v35552, maskMove557), (EN.Certificate.SharedKeys.v45021,
       maskMove1124)]⟩,
     ⟨(blockIndex 206), (blockIndex 210), mark206, mark210, template352, [
       (EN.Certificate.SharedKeys.v35553, maskMove556), (EN.Certificate.SharedKeys.v45024,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 211), mark206, mark211, template352, [
       (EN.Certificate.SharedKeys.v35554, maskMove556), (EN.Certificate.SharedKeys.v45026,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 212), mark206, mark212, template352, [
       (EN.Certificate.SharedKeys.v35555, maskMove557), (EN.Certificate.SharedKeys.v45025,
       maskMove1124)]⟩,
     ⟨(blockIndex 206), (blockIndex 213), mark206, mark213, template352, [
       (EN.Certificate.SharedKeys.v35557, maskMove556), (EN.Certificate.SharedKeys.v45027,
       maskMove1123)]⟩,
     ⟨(blockIndex 206), (blockIndex 214), mark206, mark214, template352, [
       (EN.Certificate.SharedKeys.v35556, maskMove557), (EN.Certificate.SharedKeys.v45029,
       maskMove1124)]⟩,
     ⟨(blockIndex 206), (blockIndex 224), mark206, mark224, template353, [
       (EN.Certificate.SharedKeys.v41071, maskMove566), (EN.Certificate.SharedKeys.v45263,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 226), mark206, mark226, template353, [
       (EN.Certificate.SharedKeys.v41075, maskMove567), (EN.Certificate.SharedKeys.v45267,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 227), mark206, mark227, template353, [
       (EN.Certificate.SharedKeys.v41072, maskMove567), (EN.Certificate.SharedKeys.v45266,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 228), mark206, mark228, template353, [
       (EN.Certificate.SharedKeys.v41074, maskMove567), (EN.Certificate.SharedKeys.v45265,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 229), mark206, mark229, template353, [
       (EN.Certificate.SharedKeys.v41076, maskMove567), (EN.Certificate.SharedKeys.v45268,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 230), mark206, mark230, template353, [
       (EN.Certificate.SharedKeys.v41080, maskMove567), (EN.Certificate.SharedKeys.v45272,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 231), mark206, mark231, template353, [
       (EN.Certificate.SharedKeys.v41078, maskMove567), (EN.Certificate.SharedKeys.v45270,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 232), mark206, mark232, template353, [
       (EN.Certificate.SharedKeys.v41077, maskMove567), (EN.Certificate.SharedKeys.v45269,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 233), mark206, mark233, template353, [
       (EN.Certificate.SharedKeys.v41082, maskMove567), (EN.Certificate.SharedKeys.v45275,
       maskMove1140)]⟩,
     ⟨(blockIndex 206), (blockIndex 234), mark206, mark234, template354, [
       (EN.Certificate.SharedKeys.v41269, maskMove573), (EN.Certificate.SharedKeys.v45457,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 235), mark206, mark235, template354, [
       (EN.Certificate.SharedKeys.v41319, maskMove573), (EN.Certificate.SharedKeys.v45470,
       maskMove1152)]⟩] (by checked_rfl)

end Representatives10112

namespace Representatives10144


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 206), (blockIndex 236), mark206, mark236, template354, [
      (EN.Certificate.SharedKeys.v41322, maskMove573), (EN.Certificate.SharedKeys.v45473,
      maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 237), mark206, mark237, template354, [
       (EN.Certificate.SharedKeys.v41320, maskMove573), (EN.Certificate.SharedKeys.v45472,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 238), mark206, mark238, template354, [
       (EN.Certificate.SharedKeys.v41281, maskMove573), (EN.Certificate.SharedKeys.v45474,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 239), mark206, mark239, template354, [
       (EN.Certificate.SharedKeys.v41311, maskMove573), (EN.Certificate.SharedKeys.v45477,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 240), mark206, mark240, template354, [
       (EN.Certificate.SharedKeys.v41292, maskMove573), (EN.Certificate.SharedKeys.v45475,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 241), mark206, mark241, template354, [
       (EN.Certificate.SharedKeys.v41324, maskMove573), (EN.Certificate.SharedKeys.v45479,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 242), mark206, mark242, template354, [
       (EN.Certificate.SharedKeys.v41323, maskMove573), (EN.Certificate.SharedKeys.v45478,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 243), mark206, mark243, template354, [
       (EN.Certificate.SharedKeys.v41325, maskMove573), (EN.Certificate.SharedKeys.v45481,
       maskMove1152)]⟩,
     ⟨(blockIndex 206), (blockIndex 244), mark206, mark244, template355, [
       (EN.Certificate.SharedKeys.v41729, maskMove575), (EN.Certificate.SharedKeys.v45562,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 245), mark206, mark245, template355, [
       (EN.Certificate.SharedKeys.v41742, maskMove575), (EN.Certificate.SharedKeys.v45576,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 246), mark206, mark246, template355, [
       (EN.Certificate.SharedKeys.v41746, maskMove575), (EN.Certificate.SharedKeys.v45579,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 247), mark206, mark247, template355, [
       (EN.Certificate.SharedKeys.v41743, maskMove575), (EN.Certificate.SharedKeys.v45578,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 248), mark206, mark248, template355, [
       (EN.Certificate.SharedKeys.v41744, maskMove575), (EN.Certificate.SharedKeys.v45564,
       maskMove1156)]⟩,
     ⟨(blockIndex 206), (blockIndex 249), mark206, mark249, template355, [
       (EN.Certificate.SharedKeys.v41747, maskMove575), (EN.Certificate.SharedKeys.v45580,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 250), mark206, mark250, template355, [
       (EN.Certificate.SharedKeys.v41750, maskMove575), (EN.Certificate.SharedKeys.v45583,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 251), mark206, mark251, template355, [
       (EN.Certificate.SharedKeys.v41748, maskMove575), (EN.Certificate.SharedKeys.v45581,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 252), mark206, mark252, template355, [
       (EN.Certificate.SharedKeys.v41752, maskMove575), (EN.Certificate.SharedKeys.v45585,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 253), mark206, mark253, template355, [
       (EN.Certificate.SharedKeys.v41751, maskMove575), (EN.Certificate.SharedKeys.v45584,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 254), mark206, mark254, template355, [
       (EN.Certificate.SharedKeys.v41753, maskMove575), (EN.Certificate.SharedKeys.v45587,
       maskMove1155)]⟩,
     ⟨(blockIndex 206), (blockIndex 265), mark206, mark265, template360, [
       (EN.Certificate.SharedKeys.v41100, maskMove590), (EN.Certificate.SharedKeys.v45276,
       maskMove1182)]⟩,
     ⟨(blockIndex 206), (blockIndex 267), mark206, mark267, template360, [
       (EN.Certificate.SharedKeys.v41085, maskMove590), (EN.Certificate.SharedKeys.v45277,
       maskMove1180)]⟩,
     ⟨(blockIndex 206), (blockIndex 268), mark206, mark268, template360, [
       (EN.Certificate.SharedKeys.v41092, maskMove590), (EN.Certificate.SharedKeys.v45266,
       maskMove1181)]⟩,
     ⟨(blockIndex 206), (blockIndex 269), mark206, mark269, template360, [
       (EN.Certificate.SharedKeys.v41103, maskMove590), (EN.Certificate.SharedKeys.v45282,
       maskMove1181)]⟩,
     ⟨(blockIndex 206), (blockIndex 270), mark206, mark270, template360, [
       (EN.Certificate.SharedKeys.v41101, maskMove590), (EN.Certificate.SharedKeys.v45281,
       maskMove1182)]⟩,
     ⟨(blockIndex 206), (blockIndex 271), mark206, mark271, template360, [
       (EN.Certificate.SharedKeys.v41103, maskMove591), (EN.Certificate.SharedKeys.v45282,
       maskMove1182)]⟩,
     ⟨(blockIndex 206), (blockIndex 272), mark206, mark272, template360, [
       (EN.Certificate.SharedKeys.v41102, maskMove591), (EN.Certificate.SharedKeys.v45279,
       maskMove1181)]⟩,
     ⟨(blockIndex 206), (blockIndex 273), mark206, mark273, template360, [
       (EN.Certificate.SharedKeys.v41104, maskMove590), (EN.Certificate.SharedKeys.v45280,
       maskMove1181)]⟩,
     ⟨(blockIndex 206), (blockIndex 274), mark206, mark274, template361, [
       (EN.Certificate.SharedKeys.v41272, maskMove601), (EN.Certificate.SharedKeys.v45460,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 275), mark206, mark275, template361, [
       (EN.Certificate.SharedKeys.v41340, maskMove601), (EN.Certificate.SharedKeys.v45506,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 276), mark206, mark276, template361, [
       (EN.Certificate.SharedKeys.v41322, maskMove601), (EN.Certificate.SharedKeys.v45473,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 277), mark206, mark277, template361, [
       (EN.Certificate.SharedKeys.v41329, maskMove601), (EN.Certificate.SharedKeys.v45496,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 278), mark206, mark278, template361, [
       (EN.Certificate.SharedKeys.v41314, maskMove601), (EN.Certificate.SharedKeys.v45510,
       maskMove1192)]⟩] (by checked_rfl)

end Representatives10144

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10176


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 206), (blockIndex 279), mark206, mark279, template361, [
      (EN.Certificate.SharedKeys.v41284, maskMove601), (EN.Certificate.SharedKeys.v45507,
      maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 280), mark206, mark280, template361, [
       (EN.Certificate.SharedKeys.v41295, maskMove601), (EN.Certificate.SharedKeys.v45508,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 281), mark206, mark281, template361, [
       (EN.Certificate.SharedKeys.v41342, maskMove601), (EN.Certificate.SharedKeys.v45512,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 282), mark206, mark282, template361, [
       (EN.Certificate.SharedKeys.v41341, maskMove601), (EN.Certificate.SharedKeys.v45511,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 283), mark206, mark283, template361, [
       (EN.Certificate.SharedKeys.v41343, maskMove601), (EN.Certificate.SharedKeys.v45514,
       maskMove1192)]⟩,
     ⟨(blockIndex 206), (blockIndex 284), mark206, mark284, template362, [
       (EN.Certificate.SharedKeys.v41733, maskMove603), (EN.Certificate.SharedKeys.v45566,
       maskMove1195)]⟩,
     ⟨(blockIndex 206), (blockIndex 285), mark206, mark285, template362, [
       (EN.Certificate.SharedKeys.v41788, maskMove603), (EN.Certificate.SharedKeys.v45589,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 286), mark206, mark286, template362, [
       (EN.Certificate.SharedKeys.v41746, maskMove603), (EN.Certificate.SharedKeys.v45579,
       maskMove1195)]⟩,
     ⟨(blockIndex 206), (blockIndex 287), mark206, mark287, template362, [
       (EN.Certificate.SharedKeys.v41758, maskMove603), (EN.Certificate.SharedKeys.v45590,
       maskMove1195)]⟩,
     ⟨(blockIndex 206), (blockIndex 288), mark206, mark288, template362, [
       (EN.Certificate.SharedKeys.v41769, maskMove603), (EN.Certificate.SharedKeys.v45565,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 289), mark206, mark289, template362, [
       (EN.Certificate.SharedKeys.v41792, maskMove603), (EN.Certificate.SharedKeys.v45598,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 290), mark206, mark290, template362, [
       (EN.Certificate.SharedKeys.v41789, maskMove603), (EN.Certificate.SharedKeys.v45597,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 291), mark206, mark291, template362, [
       (EN.Certificate.SharedKeys.v41790, maskMove603), (EN.Certificate.SharedKeys.v45592,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 292), mark206, mark292, template362, [
       (EN.Certificate.SharedKeys.v41794, maskMove603), (EN.Certificate.SharedKeys.v45599,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 293), mark206, mark293, template362, [
       (EN.Certificate.SharedKeys.v41793, maskMove603), (EN.Certificate.SharedKeys.v45593,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 294), mark206, mark294, template362, [
       (EN.Certificate.SharedKeys.v41795, maskMove603), (EN.Certificate.SharedKeys.v45594,
       maskMove1196)]⟩,
     ⟨(blockIndex 206), (blockIndex 295), mark206, mark295, template356, [
       (EN.Certificate.SharedKeys.v45627, maskMove616), (EN.Certificate.SharedKeys.v45896,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 296), mark206, mark296, template356, [
       (EN.Certificate.SharedKeys.v45644, maskMove616), (EN.Certificate.SharedKeys.v45905,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 297), mark206, mark297, template356, [
       (EN.Certificate.SharedKeys.v45645, maskMove616), (EN.Certificate.SharedKeys.v45906,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 298), mark206, mark298, template356, [
       (EN.Certificate.SharedKeys.v45636, maskMove616), (EN.Certificate.SharedKeys.v45907,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 299), mark206, mark299, template356, [
       (EN.Certificate.SharedKeys.v45647, maskMove616), (EN.Certificate.SharedKeys.v45914,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 300), mark206, mark300, template356, [
       (EN.Certificate.SharedKeys.v45648, maskMove616), (EN.Certificate.SharedKeys.v45915,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 301), mark206, mark301, template356, [
       (EN.Certificate.SharedKeys.v45654, maskMove616), (EN.Certificate.SharedKeys.v45916,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 302), mark206, mark302, template356, [
       (EN.Certificate.SharedKeys.v45652, maskMove616), (EN.Certificate.SharedKeys.v45909,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 303), mark206, mark303, template356, [
       (EN.Certificate.SharedKeys.v45653, maskMove616), (EN.Certificate.SharedKeys.v45910,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 304), mark206, mark304, template356, [
       (EN.Certificate.SharedKeys.v45650, maskMove616), (EN.Certificate.SharedKeys.v45911,
       maskMove1209)]⟩,
     ⟨(blockIndex 206), (blockIndex 305), mark206, mark305, template357, [
       (EN.Certificate.SharedKeys.v45689, maskMove620), (EN.Certificate.SharedKeys.v45980,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 306), mark206, mark306, template357, [
       (EN.Certificate.SharedKeys.v45706, maskMove620), (EN.Certificate.SharedKeys.v45989,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 307), mark206, mark307, template357, [
       (EN.Certificate.SharedKeys.v45707, maskMove620), (EN.Certificate.SharedKeys.v45990,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 308), mark206, mark308, template357, [
       (EN.Certificate.SharedKeys.v45698, maskMove620), (EN.Certificate.SharedKeys.v45991,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 309), mark206, mark309, template357, [
       (EN.Certificate.SharedKeys.v45689, maskMove622), (EN.Certificate.SharedKeys.v45959,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 310), mark206, mark310, template357, [
       (EN.Certificate.SharedKeys.v45708, maskMove620), (EN.Certificate.SharedKeys.v45998,
       maskMove1213)]⟩] (by checked_rfl)

end Representatives10176

namespace Representatives10208


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 206), (blockIndex 311), mark206, mark311, template357, [
      (EN.Certificate.SharedKeys.v45709, maskMove620), (EN.Certificate.SharedKeys.v45999,
      maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 312), mark206, mark312, template357, [
       (EN.Certificate.SharedKeys.v45712, maskMove620), (EN.Certificate.SharedKeys.v46000,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 313), mark206, mark313, template357, [
       (EN.Certificate.SharedKeys.v45708, maskMove622), (EN.Certificate.SharedKeys.v45993,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 314), mark206, mark314, template357, [
       (EN.Certificate.SharedKeys.v45709, maskMove622), (EN.Certificate.SharedKeys.v45994,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 315), mark206, mark315, template357, [
       (EN.Certificate.SharedKeys.v45710, maskMove622), (EN.Certificate.SharedKeys.v45995,
       maskMove1213)]⟩,
     ⟨(blockIndex 206), (blockIndex 316), mark206, mark316, template358, [
       (EN.Certificate.SharedKeys.v45817, maskMove637), (EN.Certificate.SharedKeys.v46103,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 317), mark206, mark317, template358, [
       (EN.Certificate.SharedKeys.v45860, maskMove637), (EN.Certificate.SharedKeys.v46112,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 318), mark206, mark318, template358, [
       (EN.Certificate.SharedKeys.v45861, maskMove637), (EN.Certificate.SharedKeys.v46113,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 319), mark206, mark319, template358, [
       (EN.Certificate.SharedKeys.v45854, maskMove637), (EN.Certificate.SharedKeys.v46114,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 320), mark206, mark320, template358, [
       (EN.Certificate.SharedKeys.v45837, maskMove637), (EN.Certificate.SharedKeys.v46120,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 321), mark206, mark321, template358, [
       (EN.Certificate.SharedKeys.v45838, maskMove638), (EN.Certificate.SharedKeys.v46121,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 322), mark206, mark322, template358, [
       (EN.Certificate.SharedKeys.v45827, maskMove637), (EN.Certificate.SharedKeys.v46106,
       maskMove1235)]⟩,
     ⟨(blockIndex 206), (blockIndex 323), mark206, mark323, template358, [
       (EN.Certificate.SharedKeys.v45867, maskMove637), (EN.Certificate.SharedKeys.v46122,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 324), mark206, mark324, template358, [
       (EN.Certificate.SharedKeys.v45865, maskMove637), (EN.Certificate.SharedKeys.v46115,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 325), mark206, mark325, template358, [
       (EN.Certificate.SharedKeys.v45866, maskMove637), (EN.Certificate.SharedKeys.v46116,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 326), mark206, mark326, template358, [
       (EN.Certificate.SharedKeys.v45863, maskMove637), (EN.Certificate.SharedKeys.v46117,
       maskMove1233)]⟩,
     ⟨(blockIndex 206), (blockIndex 327), mark206, mark327, template359, [
       (EN.Certificate.SharedKeys.v46043, maskMove642), (EN.Certificate.SharedKeys.v46162,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 328), mark206, mark328, template359, [
       (EN.Certificate.SharedKeys.v46062, maskMove642), (EN.Certificate.SharedKeys.v46171,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 329), mark206, mark329, template359, [
       (EN.Certificate.SharedKeys.v46063, maskMove642), (EN.Certificate.SharedKeys.v46172,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 330), mark206, mark330, template359, [
       (EN.Certificate.SharedKeys.v46053, maskMove642), (EN.Certificate.SharedKeys.v46173,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 331), mark206, mark331, template359, [
       (EN.Certificate.SharedKeys.v46043, maskMove644), (EN.Certificate.SharedKeys.v46143,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 332), mark206, mark332, template359, [
       (EN.Certificate.SharedKeys.v46065, maskMove642), (EN.Certificate.SharedKeys.v46179,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 333), mark206, mark333, template359, [
       (EN.Certificate.SharedKeys.v46066, maskMove642), (EN.Certificate.SharedKeys.v46180,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 334), mark206, mark334, template359, [
       (EN.Certificate.SharedKeys.v46064, maskMove642), (EN.Certificate.SharedKeys.v46165,
       maskMove1243)]⟩,
     ⟨(blockIndex 206), (blockIndex 335), mark206, mark335, template359, [
       (EN.Certificate.SharedKeys.v46069, maskMove642), (EN.Certificate.SharedKeys.v46181,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 336), mark206, mark336, template359, [
       (EN.Certificate.SharedKeys.v46065, maskMove644), (EN.Certificate.SharedKeys.v46174,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 337), mark206, mark337, template359, [
       (EN.Certificate.SharedKeys.v46066, maskMove644), (EN.Certificate.SharedKeys.v46175,
       maskMove1241)]⟩,
     ⟨(blockIndex 206), (blockIndex 338), mark206, mark338, template359, [
       (EN.Certificate.SharedKeys.v46067, maskMove644), (EN.Certificate.SharedKeys.v46176,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 208), mark208, mark208, template352, [
       (EN.Certificate.SharedKeys.v35543, maskMove556), (EN.Certificate.SharedKeys.v45040,
       maskMove1123)]⟩,
     ⟨(blockIndex 208), (blockIndex 209), mark208, mark209, template352, [
       (EN.Certificate.SharedKeys.v35545, maskMove557), (EN.Certificate.SharedKeys.v45032,
       maskMove1124)]⟩,
     ⟨(blockIndex 208), (blockIndex 210), mark208, mark210, template352, [
       (EN.Certificate.SharedKeys.v35546, maskMove556), (EN.Certificate.SharedKeys.v45041,
       maskMove1123)]⟩,
     ⟨(blockIndex 208), (blockIndex 212), mark208, mark212, template352, [
       (EN.Certificate.SharedKeys.v35547, maskMove557), (EN.Certificate.SharedKeys.v45042,
       maskMove1124)]⟩] (by checked_rfl)

end Representatives10208

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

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
    [⟨(blockIndex 13), (blockIndex 338), mark13, mark338, template63, [
      (EN.Certificate.SharedKeys.v14474, maskMove133)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), mark14, mark14, template64, [
       (EN.Certificate.SharedKeys.v16171, maskMove138), (EN.Certificate.SharedKeys.v21745,
       maskMove680)]⟩,
     ⟨(blockIndex 14), (blockIndex 15), mark14, mark15, template64, [
       (EN.Certificate.SharedKeys.v16172, maskMove139), (EN.Certificate.SharedKeys.v21736,
       maskMove681)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), mark14, mark16, template65, [
       (EN.Certificate.SharedKeys.v04683, maskMove6)]⟩,
     ⟨(blockIndex 14), (blockIndex 17), mark14, mark17, template64, [
       (EN.Certificate.SharedKeys.v16173, maskMove138), (EN.Certificate.SharedKeys.v21747,
       maskMove680)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), mark14, mark22, template66, [
       (EN.Certificate.SharedKeys.v04656, maskMove6)]⟩,
     ⟨(blockIndex 14), (blockIndex 23), mark14, mark23, template67, [
       (EN.Certificate.SharedKeys.v16487, maskMove143), (EN.Certificate.SharedKeys.v22399,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 24), mark14, mark24, template66, [
       (EN.Certificate.SharedKeys.v04655, maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), mark14, mark25, template67, [
       (EN.Certificate.SharedKeys.v16493, maskMove143), (EN.Certificate.SharedKeys.v22407,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), mark14, mark28, template66, [
       (EN.Certificate.SharedKeys.v04672, maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), mark14, mark29, template67, [
       (EN.Certificate.SharedKeys.v16498, maskMove143), (EN.Certificate.SharedKeys.v22419,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 30), mark14, mark30, template66, [
       (EN.Certificate.SharedKeys.v04682, maskMove9)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), mark14, mark31, template67, [
       (EN.Certificate.SharedKeys.v16500, maskMove143), (EN.Certificate.SharedKeys.v22422,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 34), mark14, mark34, template67, [
       (EN.Certificate.SharedKeys.v16501, maskMove143), (EN.Certificate.SharedKeys.v22420,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), mark14, mark35, template66, [
       (EN.Certificate.SharedKeys.v04681, maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 36), mark14, mark36, template67, [
       (EN.Certificate.SharedKeys.v16502, maskMove143), (EN.Certificate.SharedKeys.v22423,
       maskMove682)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), mark14, mark37, template68, [
       (EN.Certificate.SharedKeys.v16644, maskMove146), (EN.Certificate.SharedKeys.v22447,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 38), mark14, mark38, template68, [
       (EN.Certificate.SharedKeys.v16651, maskMove146), (EN.Certificate.SharedKeys.v22455,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 40), mark14, mark40, template68, [
       (EN.Certificate.SharedKeys.v16661, maskMove146), (EN.Certificate.SharedKeys.v22467,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 41), mark14, mark41, template68, [
       (EN.Certificate.SharedKeys.v16657, maskMove146), (EN.Certificate.SharedKeys.v22439,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 42), mark14, mark42, template68, [
       (EN.Certificate.SharedKeys.v16663, maskMove146), (EN.Certificate.SharedKeys.v22470,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 44), mark14, mark44, template68, [
       (EN.Certificate.SharedKeys.v16664, maskMove146), (EN.Certificate.SharedKeys.v22468,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 45), mark14, mark45, template68, [
       (EN.Certificate.SharedKeys.v16665, maskMove146), (EN.Certificate.SharedKeys.v22471,
       maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 70), mark14, mark70, template72, [
       (EN.Certificate.SharedKeys.v17826, maskMove168), (EN.Certificate.SharedKeys.v23080,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), mark14, mark72, template72, [
       (EN.Certificate.SharedKeys.v17833, maskMove168), (EN.Certificate.SharedKeys.v23089,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), mark14, mark73, template72, [
       (EN.Certificate.SharedKeys.v17837, maskMove168), (EN.Certificate.SharedKeys.v23100,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), mark14, mark74, template72, [
       (EN.Certificate.SharedKeys.v17839, maskMove168), (EN.Certificate.SharedKeys.v23103,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), mark14, mark75, template72, [
       (EN.Certificate.SharedKeys.v17840, maskMove168), (EN.Certificate.SharedKeys.v23104,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 76), mark14, mark76, template72, [
       (EN.Certificate.SharedKeys.v17841, maskMove168), (EN.Certificate.SharedKeys.v23101,
       maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 79), mark14, mark79, template73, [
       (EN.Certificate.SharedKeys.v17898, maskMove170), (EN.Certificate.SharedKeys.v23131,
       maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 81), mark14, mark81, template73, [
       (EN.Certificate.SharedKeys.v17904, maskMove170), (EN.Certificate.SharedKeys.v23140,
       maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), mark14, mark82, template73, [
       (EN.Certificate.SharedKeys.v17908, maskMove170), (EN.Certificate.SharedKeys.v23151,
       maskMove702)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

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
    [⟨(blockIndex 14), (blockIndex 83), mark14, mark83, template73, [
      (EN.Certificate.SharedKeys.v17904, maskMove172), (EN.Certificate.SharedKeys.v23122,
      maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), mark14, mark84, template73, [
       (EN.Certificate.SharedKeys.v17910, maskMove170), (EN.Certificate.SharedKeys.v23154,
       maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), mark14, mark85, template73, [
       (EN.Certificate.SharedKeys.v17911, maskMove170), (EN.Certificate.SharedKeys.v23155,
       maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), mark14, mark86, template73, [
       (EN.Certificate.SharedKeys.v17911, maskMove172), (EN.Certificate.SharedKeys.v23152,
       maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 151), mark14, mark151, template76, [
       (EN.Certificate.SharedKeys.v21595, maskMove232), (EN.Certificate.SharedKeys.v23424,
       maskMove754)]⟩,
     ⟨(blockIndex 14), (blockIndex 154), mark14, mark154, template76, [
       (EN.Certificate.SharedKeys.v21600, maskMove232), (EN.Certificate.SharedKeys.v23435,
       maskMove754)]⟩,
     ⟨(blockIndex 14), (blockIndex 155), mark14, mark155, template76, [
       (EN.Certificate.SharedKeys.v21602, maskMove232), (EN.Certificate.SharedKeys.v23438,
       maskMove754)]⟩,
     ⟨(blockIndex 14), (blockIndex 157), mark14, mark157, template76, [
       (EN.Certificate.SharedKeys.v21603, maskMove232), (EN.Certificate.SharedKeys.v23436,
       maskMove754)]⟩,
     ⟨(blockIndex 14), (blockIndex 161), mark14, mark161, template77, [
       (EN.Certificate.SharedKeys.v21612, maskMove235), (EN.Certificate.SharedKeys.v23458,
       maskMove756)]⟩,
     ⟨(blockIndex 14), (blockIndex 164), mark14, mark164, template77, [
       (EN.Certificate.SharedKeys.v21615, maskMove235), (EN.Certificate.SharedKeys.v23469,
       maskMove756)]⟩,
     ⟨(blockIndex 14), (blockIndex 165), mark14, mark165, template77, [
       (EN.Certificate.SharedKeys.v21612, maskMove241), (EN.Certificate.SharedKeys.v23451,
       maskMove756)]⟩,
     ⟨(blockIndex 14), (blockIndex 166), mark14, mark166, template77, [
       (EN.Certificate.SharedKeys.v21617, maskMove235), (EN.Certificate.SharedKeys.v23472,
       maskMove756)]⟩,
     ⟨(blockIndex 14), (blockIndex 168), mark14, mark168, template77, [
       (EN.Certificate.SharedKeys.v21617, maskMove238), (EN.Certificate.SharedKeys.v23470,
       maskMove756)]⟩,
     ⟨(blockIndex 14), (blockIndex 172), mark14, mark172, template78, [
       (EN.Certificate.SharedKeys.v04654, maskMove6)]⟩,
     ⟨(blockIndex 14), (blockIndex 173), mark14, mark173, template79, [
       (EN.Certificate.SharedKeys.v21668, maskMove284), (EN.Certificate.SharedKeys.v23576,
       maskMove817)]⟩,
     ⟨(blockIndex 14), (blockIndex 178), mark14, mark178, template78, [
       (EN.Certificate.SharedKeys.v04671, maskMove6)]⟩,
     ⟨(blockIndex 14), (blockIndex 179), mark14, mark179, template79, [
       (EN.Certificate.SharedKeys.v21667, maskMove284), (EN.Certificate.SharedKeys.v23580,
       maskMove817)]⟩,
     ⟨(blockIndex 14), (blockIndex 180), mark14, mark180, template78, [
       (EN.Certificate.SharedKeys.v04680, maskMove6)]⟩,
     ⟨(blockIndex 14), (blockIndex 181), mark14, mark181, template79, [
       (EN.Certificate.SharedKeys.v21671, maskMove284), (EN.Certificate.SharedKeys.v23584,
       maskMove817)]⟩,
     ⟨(blockIndex 14), (blockIndex 186), mark14, mark186, template79, [
       (EN.Certificate.SharedKeys.v21670, maskMove284), (EN.Certificate.SharedKeys.v23582,
       maskMove817)]⟩,
     ⟨(blockIndex 14), (blockIndex 187), mark14, mark187, template80, [
       (EN.Certificate.SharedKeys.v21734, maskMove286), (EN.Certificate.SharedKeys.v23597,
       maskMove820)]⟩,
     ⟨(blockIndex 14), (blockIndex 190), mark14, mark190, template80, [
       (EN.Certificate.SharedKeys.v21733, maskMove286), (EN.Certificate.SharedKeys.v23601,
       maskMove820)]⟩,
     ⟨(blockIndex 14), (blockIndex 191), mark14, mark191, template80, [
       (EN.Certificate.SharedKeys.v21735, maskMove286), (EN.Certificate.SharedKeys.v23592,
       maskMove820)]⟩,
     ⟨(blockIndex 14), (blockIndex 192), mark14, mark192, template80, [
       (EN.Certificate.SharedKeys.v21738, maskMove286), (EN.Certificate.SharedKeys.v23605,
       maskMove820)]⟩,
     ⟨(blockIndex 14), (blockIndex 195), mark14, mark195, template80, [
       (EN.Certificate.SharedKeys.v21737, maskMove286), (EN.Certificate.SharedKeys.v23603,
       maskMove820)]⟩,
     ⟨(blockIndex 14), (blockIndex 196), mark14, mark196, template81, [
       (EN.Certificate.SharedKeys.v22398, maskMove299), (EN.Certificate.SharedKeys.v23839,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 197), mark14, mark197, template81, [
       (EN.Certificate.SharedKeys.v22406, maskMove299), (EN.Certificate.SharedKeys.v23846,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 199), mark14, mark199, template81, [
       (EN.Certificate.SharedKeys.v22413, maskMove299), (EN.Certificate.SharedKeys.v23852,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 200), mark14, mark200, template81, [
       (EN.Certificate.SharedKeys.v22417, maskMove299), (EN.Certificate.SharedKeys.v23857,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 202), mark14, mark202, template81, [
       (EN.Certificate.SharedKeys.v22415, maskMove299), (EN.Certificate.SharedKeys.v23854,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 203), mark14, mark203, template81, [
       (EN.Certificate.SharedKeys.v22418, maskMove299), (EN.Certificate.SharedKeys.v23858,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 204), mark14, mark204, template81, [
       (EN.Certificate.SharedKeys.v22416, maskMove299), (EN.Certificate.SharedKeys.v23855,
       maskMove832)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10240


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 208), (blockIndex 213), mark208, mark213, template352, [
      (EN.Certificate.SharedKeys.v35549, maskMove556), (EN.Certificate.SharedKeys.v45043,
      maskMove1123)]⟩,
     ⟨(blockIndex 208), (blockIndex 214), mark208, mark214, template352, [
       (EN.Certificate.SharedKeys.v35548, maskMove557), (EN.Certificate.SharedKeys.v45045,
       maskMove1124)]⟩,
     ⟨(blockIndex 208), (blockIndex 227), mark208, mark227, template353, [
       (EN.Certificate.SharedKeys.v41083, maskMove566), (EN.Certificate.SharedKeys.v45276,
       maskMove1140)]⟩,
     ⟨(blockIndex 208), (blockIndex 228), mark208, mark228, template353, [
       (EN.Certificate.SharedKeys.v41084, maskMove566), (EN.Certificate.SharedKeys.v45267,
       maskMove1141)]⟩,
     ⟨(blockIndex 208), (blockIndex 229), mark208, mark229, template353, [
       (EN.Certificate.SharedKeys.v41086, maskMove566), (EN.Certificate.SharedKeys.v45278,
       maskMove1140)]⟩,
     ⟨(blockIndex 208), (blockIndex 230), mark208, mark230, template353, [
       (EN.Certificate.SharedKeys.v41088, maskMove566), (EN.Certificate.SharedKeys.v45280,
       maskMove1139)]⟩,
     ⟨(blockIndex 208), (blockIndex 231), mark208, mark231, template353, [
       (EN.Certificate.SharedKeys.v41088, maskMove567), (EN.Certificate.SharedKeys.v45280,
       maskMove1140)]⟩,
     ⟨(blockIndex 208), (blockIndex 232), mark208, mark232, template353, [
       (EN.Certificate.SharedKeys.v41087, maskMove567), (EN.Certificate.SharedKeys.v45279,
       maskMove1140)]⟩,
     ⟨(blockIndex 208), (blockIndex 233), mark208, mark233, template353, [
       (EN.Certificate.SharedKeys.v41089, maskMove566), (EN.Certificate.SharedKeys.v45282,
       maskMove1139)]⟩,
     ⟨(blockIndex 208), (blockIndex 234), mark208, mark234, template354, [
       (EN.Certificate.SharedKeys.v41270, maskMove573), (EN.Certificate.SharedKeys.v45459,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 235), mark208, mark235, template354, [
       (EN.Certificate.SharedKeys.v41320, maskMove573), (EN.Certificate.SharedKeys.v45472,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 236), mark208, mark236, template354, [
       (EN.Certificate.SharedKeys.v41329, maskMove573), (EN.Certificate.SharedKeys.v45496,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 237), mark208, mark237, template354, [
       (EN.Certificate.SharedKeys.v41327, maskMove573), (EN.Certificate.SharedKeys.v45495,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 238), mark208, mark238, template354, [
       (EN.Certificate.SharedKeys.v41282, maskMove573), (EN.Certificate.SharedKeys.v45497,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 239), mark208, mark239, template354, [
       (EN.Certificate.SharedKeys.v41312, maskMove573), (EN.Certificate.SharedKeys.v45500,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 240), mark208, mark240, template354, [
       (EN.Certificate.SharedKeys.v41293, maskMove573), (EN.Certificate.SharedKeys.v45498,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 241), mark208, mark241, template354, [
       (EN.Certificate.SharedKeys.v41331, maskMove573), (EN.Certificate.SharedKeys.v45502,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 242), mark208, mark242, template354, [
       (EN.Certificate.SharedKeys.v41330, maskMove573), (EN.Certificate.SharedKeys.v45501,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 243), mark208, mark243, template354, [
       (EN.Certificate.SharedKeys.v41332, maskMove573), (EN.Certificate.SharedKeys.v45504,
       maskMove1152)]⟩,
     ⟨(blockIndex 208), (blockIndex 244), mark208, mark244, template355, [
       (EN.Certificate.SharedKeys.v41730, maskMove575), (EN.Certificate.SharedKeys.v45565,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 245), mark208, mark245, template355, [
       (EN.Certificate.SharedKeys.v41743, maskMove575), (EN.Certificate.SharedKeys.v45578,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 246), mark208, mark246, template355, [
       (EN.Certificate.SharedKeys.v41758, maskMove575), (EN.Certificate.SharedKeys.v45590,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 247), mark208, mark247, template355, [
       (EN.Certificate.SharedKeys.v41755, maskMove575), (EN.Certificate.SharedKeys.v45589,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 248), mark208, mark248, template355, [
       (EN.Certificate.SharedKeys.v41756, maskMove575), (EN.Certificate.SharedKeys.v45566,
       maskMove1156)]⟩,
     ⟨(blockIndex 208), (blockIndex 249), mark208, mark249, template355, [
       (EN.Certificate.SharedKeys.v41759, maskMove575), (EN.Certificate.SharedKeys.v45591,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 250), mark208, mark250, template355, [
       (EN.Certificate.SharedKeys.v41762, maskMove575), (EN.Certificate.SharedKeys.v45594,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 251), mark208, mark251, template355, [
       (EN.Certificate.SharedKeys.v41760, maskMove575), (EN.Certificate.SharedKeys.v45592,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 252), mark208, mark252, template355, [
       (EN.Certificate.SharedKeys.v41764, maskMove575), (EN.Certificate.SharedKeys.v45596,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 253), mark208, mark253, template355, [
       (EN.Certificate.SharedKeys.v41763, maskMove575), (EN.Certificate.SharedKeys.v45595,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 254), mark208, mark254, template355, [
       (EN.Certificate.SharedKeys.v41765, maskMove575), (EN.Certificate.SharedKeys.v45598,
       maskMove1155)]⟩,
     ⟨(blockIndex 208), (blockIndex 295), mark208, mark295, template356, [
       (EN.Certificate.SharedKeys.v45626, maskMove616), (EN.Certificate.SharedKeys.v45897,
       maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 296), mark208, mark296, template356, [
       (EN.Certificate.SharedKeys.v45636, maskMove616), (EN.Certificate.SharedKeys.v45907,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives10240

namespace Representatives10272


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 208), (blockIndex 298), mark208, mark298, template356, [
      (EN.Certificate.SharedKeys.v45635, maskMove616), (EN.Certificate.SharedKeys.v45917,
      maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 299), mark208, mark299, template356, [
       (EN.Certificate.SharedKeys.v45638, maskMove616), (EN.Certificate.SharedKeys.v45923,
       maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 301), mark208, mark301, template356, [
       (EN.Certificate.SharedKeys.v45643, maskMove616), (EN.Certificate.SharedKeys.v45924,
       maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 302), mark208, mark302, template356, [
       (EN.Certificate.SharedKeys.v45642, maskMove616), (EN.Certificate.SharedKeys.v45919,
       maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 304), mark208, mark304, template356, [
       (EN.Certificate.SharedKeys.v45640, maskMove616), (EN.Certificate.SharedKeys.v45920,
       maskMove1209)]⟩,
     ⟨(blockIndex 208), (blockIndex 305), mark208, mark305, template357, [
       (EN.Certificate.SharedKeys.v45687, maskMove620), (EN.Certificate.SharedKeys.v45981,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 306), mark208, mark306, template357, [
       (EN.Certificate.SharedKeys.v45698, maskMove620), (EN.Certificate.SharedKeys.v45991,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 308), mark208, mark308, template357, [
       (EN.Certificate.SharedKeys.v45697, maskMove620), (EN.Certificate.SharedKeys.v46001,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 309), mark208, mark309, template357, [
       (EN.Certificate.SharedKeys.v45690, maskMove622), (EN.Certificate.SharedKeys.v45960,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 310), mark208, mark310, template357, [
       (EN.Certificate.SharedKeys.v45700, maskMove620), (EN.Certificate.SharedKeys.v46007,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 312), mark208, mark312, template357, [
       (EN.Certificate.SharedKeys.v45705, maskMove620), (EN.Certificate.SharedKeys.v46008,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 313), mark208, mark313, template357, [
       (EN.Certificate.SharedKeys.v45704, maskMove620), (EN.Certificate.SharedKeys.v46003,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 315), mark208, mark315, template357, [
       (EN.Certificate.SharedKeys.v45702, maskMove620), (EN.Certificate.SharedKeys.v46004,
       maskMove1213)]⟩,
     ⟨(blockIndex 208), (blockIndex 316), mark208, mark316, template358, [
       (EN.Certificate.SharedKeys.v45816, maskMove637), (EN.Certificate.SharedKeys.v46104,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 317), mark208, mark317, template358, [
       (EN.Certificate.SharedKeys.v45854, maskMove637), (EN.Certificate.SharedKeys.v46114,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 319), mark208, mark319, template358, [
       (EN.Certificate.SharedKeys.v45853, maskMove637), (EN.Certificate.SharedKeys.v46123,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 320), mark208, mark320, template358, [
       (EN.Certificate.SharedKeys.v45836, maskMove637), (EN.Certificate.SharedKeys.v46127,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 322), mark208, mark322, template358, [
       (EN.Certificate.SharedKeys.v45826, maskMove637), (EN.Certificate.SharedKeys.v46107,
       maskMove1235)]⟩,
     ⟨(blockIndex 208), (blockIndex 323), mark208, mark323, template358, [
       (EN.Certificate.SharedKeys.v45859, maskMove637), (EN.Certificate.SharedKeys.v46128,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 324), mark208, mark324, template358, [
       (EN.Certificate.SharedKeys.v45858, maskMove637), (EN.Certificate.SharedKeys.v46117,
       maskMove1235)]⟩,
     ⟨(blockIndex 208), (blockIndex 326), mark208, mark326, template358, [
       (EN.Certificate.SharedKeys.v45856, maskMove637), (EN.Certificate.SharedKeys.v46124,
       maskMove1233)]⟩,
     ⟨(blockIndex 208), (blockIndex 327), mark208, mark327, template359, [
       (EN.Certificate.SharedKeys.v46041, maskMove642), (EN.Certificate.SharedKeys.v46163,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 328), mark208, mark328, template359, [
       (EN.Certificate.SharedKeys.v46053, maskMove642), (EN.Certificate.SharedKeys.v46173,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 330), mark208, mark330, template359, [
       (EN.Certificate.SharedKeys.v46052, maskMove642), (EN.Certificate.SharedKeys.v46182,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 331), mark208, mark331, template359, [
       (EN.Certificate.SharedKeys.v46044, maskMove644), (EN.Certificate.SharedKeys.v46144,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 332), mark208, mark332, template359, [
       (EN.Certificate.SharedKeys.v46056, maskMove642), (EN.Certificate.SharedKeys.v46186,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 334), mark208, mark334, template359, [
       (EN.Certificate.SharedKeys.v46055, maskMove642), (EN.Certificate.SharedKeys.v46166,
       maskMove1243)]⟩,
     ⟨(blockIndex 208), (blockIndex 335), mark208, mark335, template359, [
       (EN.Certificate.SharedKeys.v46061, maskMove642), (EN.Certificate.SharedKeys.v46187,
       maskMove1241)]⟩,
     ⟨(blockIndex 208), (blockIndex 336), mark208, mark336, template359, [
       (EN.Certificate.SharedKeys.v46060, maskMove642), (EN.Certificate.SharedKeys.v46176,
       maskMove1243)]⟩,
     ⟨(blockIndex 208), (blockIndex 338), mark208, mark338, template359, [
       (EN.Certificate.SharedKeys.v46058, maskMove642), (EN.Certificate.SharedKeys.v46183,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 209), mark209, mark209, template352, [
       (EN.Certificate.SharedKeys.v35559, maskMove556), (EN.Certificate.SharedKeys.v45031,
       maskMove1123)]⟩,
     ⟨(blockIndex 209), (blockIndex 210), mark209, mark210, template352, [
       (EN.Certificate.SharedKeys.v35560, maskMove556), (EN.Certificate.SharedKeys.v45033,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives10272

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10304


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 209), (blockIndex 212), mark209, mark212, template352, [
      (EN.Certificate.SharedKeys.v35562, maskMove556), (EN.Certificate.SharedKeys.v45035,
      maskMove1123)]⟩,
     ⟨(blockIndex 209), (blockIndex 213), mark209, mark213, template352, [
       (EN.Certificate.SharedKeys.v35565, maskMove556), (EN.Certificate.SharedKeys.v45036,
       maskMove1123)]⟩,
     ⟨(blockIndex 209), (blockIndex 214), mark209, mark214, template352, [
       (EN.Certificate.SharedKeys.v35564, maskMove556), (EN.Certificate.SharedKeys.v45039,
       maskMove1123)]⟩,
     ⟨(blockIndex 209), (blockIndex 228), mark209, mark228, template353, [
       (EN.Certificate.SharedKeys.v41091, maskMove566), (EN.Certificate.SharedKeys.v45263,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 229), mark209, mark229, template353, [
       (EN.Certificate.SharedKeys.v41093, maskMove567), (EN.Certificate.SharedKeys.v45273,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 230), mark209, mark230, template353, [
       (EN.Certificate.SharedKeys.v41097, maskMove567), (EN.Certificate.SharedKeys.v45275,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 231), mark209, mark231, template353, [
       (EN.Certificate.SharedKeys.v41095, maskMove567), (EN.Certificate.SharedKeys.v45274,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 232), mark209, mark232, template353, [
       (EN.Certificate.SharedKeys.v41094, maskMove567), (EN.Certificate.SharedKeys.v45271,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 233), mark209, mark233, template353, [
       (EN.Certificate.SharedKeys.v41099, maskMove567), (EN.Certificate.SharedKeys.v45272,
       maskMove1142)]⟩,
     ⟨(blockIndex 209), (blockIndex 234), mark209, mark234, template354, [
       (EN.Certificate.SharedKeys.v41271, maskMove573), (EN.Certificate.SharedKeys.v45458,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 235), mark209, mark235, template354, [
       (EN.Certificate.SharedKeys.v41321, maskMove573), (EN.Certificate.SharedKeys.v45471,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 236), mark209, mark236, template354, [
       (EN.Certificate.SharedKeys.v41335, maskMove573), (EN.Certificate.SharedKeys.v45485,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 237), mark209, mark237, template354, [
       (EN.Certificate.SharedKeys.v41328, maskMove573), (EN.Certificate.SharedKeys.v45484,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 238), mark209, mark238, template354, [
       (EN.Certificate.SharedKeys.v41283, maskMove573), (EN.Certificate.SharedKeys.v45486,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 239), mark209, mark239, template354, [
       (EN.Certificate.SharedKeys.v41313, maskMove573), (EN.Certificate.SharedKeys.v45489,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 240), mark209, mark240, template354, [
       (EN.Certificate.SharedKeys.v41294, maskMove573), (EN.Certificate.SharedKeys.v45487,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 241), mark209, mark241, template354, [
       (EN.Certificate.SharedKeys.v41337, maskMove573), (EN.Certificate.SharedKeys.v45491,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 242), mark209, mark242, template354, [
       (EN.Certificate.SharedKeys.v41336, maskMove573), (EN.Certificate.SharedKeys.v45490,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 243), mark209, mark243, template354, [
       (EN.Certificate.SharedKeys.v41338, maskMove573), (EN.Certificate.SharedKeys.v45493,
       maskMove1152)]⟩,
     ⟨(blockIndex 209), (blockIndex 244), mark209, mark244, template355, [
       (EN.Certificate.SharedKeys.v41732, maskMove575), (EN.Certificate.SharedKeys.v45564,
       maskMove1155)]⟩,
     ⟨(blockIndex 209), (blockIndex 245), mark209, mark245, template355, [
       (EN.Certificate.SharedKeys.v41745, maskMove575), (EN.Certificate.SharedKeys.v45577,
       maskMove1155)]⟩,
     ⟨(blockIndex 209), (blockIndex 246), mark209, mark246, template355, [
       (EN.Certificate.SharedKeys.v41779, maskMove575), (EN.Certificate.SharedKeys.v45578,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 247), mark209, mark247, template355, [
       (EN.Certificate.SharedKeys.v41757, maskMove575), (EN.Certificate.SharedKeys.v45579,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 248), mark209, mark248, template355, [
       (EN.Certificate.SharedKeys.v41768, maskMove575), (EN.Certificate.SharedKeys.v45562,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 249), mark209, mark249, template355, [
       (EN.Certificate.SharedKeys.v41780, maskMove575), (EN.Certificate.SharedKeys.v45586,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 250), mark209, mark250, template355, [
       (EN.Certificate.SharedKeys.v41783, maskMove575), (EN.Certificate.SharedKeys.v45587,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 251), mark209, mark251, template355, [
       (EN.Certificate.SharedKeys.v41781, maskMove575), (EN.Certificate.SharedKeys.v45581,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 252), mark209, mark252, template355, [
       (EN.Certificate.SharedKeys.v41785, maskMove575), (EN.Certificate.SharedKeys.v45588,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 253), mark209, mark253, template355, [
       (EN.Certificate.SharedKeys.v41784, maskMove575), (EN.Certificate.SharedKeys.v45582,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 254), mark209, mark254, template355, [
       (EN.Certificate.SharedKeys.v41786, maskMove575), (EN.Certificate.SharedKeys.v45583,
       maskMove1156)]⟩,
     ⟨(blockIndex 209), (blockIndex 295), mark209, mark295, template356, [
       (EN.Certificate.SharedKeys.v45628, maskMove616), (EN.Certificate.SharedKeys.v45885,
       maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 296), mark209, mark296, template356, [
       (EN.Certificate.SharedKeys.v45646, maskMove616), (EN.Certificate.SharedKeys.v45886,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives10304

namespace Representatives10336


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 209), (blockIndex 298), mark209, mark298, template356, [
      (EN.Certificate.SharedKeys.v45637, maskMove616), (EN.Certificate.SharedKeys.v45887,
      maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 299), mark209, mark299, template356, [
       (EN.Certificate.SharedKeys.v45656, maskMove616), (EN.Certificate.SharedKeys.v45893,
       maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 301), mark209, mark301, template356, [
       (EN.Certificate.SharedKeys.v45661, maskMove616), (EN.Certificate.SharedKeys.v45894,
       maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 302), mark209, mark302, template356, [
       (EN.Certificate.SharedKeys.v45660, maskMove616), (EN.Certificate.SharedKeys.v45889,
       maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 304), mark209, mark304, template356, [
       (EN.Certificate.SharedKeys.v45658, maskMove616), (EN.Certificate.SharedKeys.v45890,
       maskMove1209)]⟩,
     ⟨(blockIndex 209), (blockIndex 305), mark209, mark305, template357, [
       (EN.Certificate.SharedKeys.v45690, maskMove620), (EN.Certificate.SharedKeys.v45969,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 306), mark209, mark306, template357, [
       (EN.Certificate.SharedKeys.v45698, maskMove622), (EN.Certificate.SharedKeys.v45970,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 308), mark209, mark308, template357, [
       (EN.Certificate.SharedKeys.v45699, maskMove620), (EN.Certificate.SharedKeys.v45971,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 309), mark209, mark309, template357, [
       (EN.Certificate.SharedKeys.v45687, maskMove622), (EN.Certificate.SharedKeys.v45957,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 310), mark209, mark310, template357, [
       (EN.Certificate.SharedKeys.v45704, maskMove622), (EN.Certificate.SharedKeys.v45977,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 312), mark209, mark312, template357, [
       (EN.Certificate.SharedKeys.v45705, maskMove622), (EN.Certificate.SharedKeys.v45978,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 313), mark209, mark313, template357, [
       (EN.Certificate.SharedKeys.v45700, maskMove622), (EN.Certificate.SharedKeys.v45973,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 315), mark209, mark315, template357, [
       (EN.Certificate.SharedKeys.v45701, maskMove622), (EN.Certificate.SharedKeys.v45974,
       maskMove1213)]⟩,
     ⟨(blockIndex 209), (blockIndex 316), mark209, mark316, template358, [
       (EN.Certificate.SharedKeys.v45818, maskMove637), (EN.Certificate.SharedKeys.v46091,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 317), mark209, mark317, template358, [
       (EN.Certificate.SharedKeys.v45862, maskMove637), (EN.Certificate.SharedKeys.v46092,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 319), mark209, mark319, template358, [
       (EN.Certificate.SharedKeys.v45855, maskMove637), (EN.Certificate.SharedKeys.v46093,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 320), mark209, mark320, template358, [
       (EN.Certificate.SharedKeys.v45839, maskMove637), (EN.Certificate.SharedKeys.v46100,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 322), mark209, mark322, template358, [
       (EN.Certificate.SharedKeys.v45828, maskMove637), (EN.Certificate.SharedKeys.v46095,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 323), mark209, mark323, template358, [
       (EN.Certificate.SharedKeys.v45872, maskMove637), (EN.Certificate.SharedKeys.v46101,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 324), mark209, mark324, template358, [
       (EN.Certificate.SharedKeys.v45871, maskMove637), (EN.Certificate.SharedKeys.v46096,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 326), mark209, mark326, template358, [
       (EN.Certificate.SharedKeys.v45869, maskMove637), (EN.Certificate.SharedKeys.v46097,
       maskMove1233)]⟩,
     ⟨(blockIndex 209), (blockIndex 327), mark209, mark327, template359, [
       (EN.Certificate.SharedKeys.v46044, maskMove642), (EN.Certificate.SharedKeys.v46150,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 328), mark209, mark328, template359, [
       (EN.Certificate.SharedKeys.v46053, maskMove644), (EN.Certificate.SharedKeys.v46151,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 330), mark209, mark330, template359, [
       (EN.Certificate.SharedKeys.v46054, maskMove642), (EN.Certificate.SharedKeys.v46152,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 331), mark209, mark331, template359, [
       (EN.Certificate.SharedKeys.v46041, maskMove644), (EN.Certificate.SharedKeys.v46141,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 332), mark209, mark332, template359, [
       (EN.Certificate.SharedKeys.v46060, maskMove644), (EN.Certificate.SharedKeys.v46159,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 334), mark209, mark334, template359, [
       (EN.Certificate.SharedKeys.v46055, maskMove644), (EN.Certificate.SharedKeys.v46154,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 335), mark209, mark335, template359, [
       (EN.Certificate.SharedKeys.v46061, maskMove644), (EN.Certificate.SharedKeys.v46160,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 336), mark209, mark336, template359, [
       (EN.Certificate.SharedKeys.v46056, maskMove644), (EN.Certificate.SharedKeys.v46155,
       maskMove1241)]⟩,
     ⟨(blockIndex 209), (blockIndex 338), mark209, mark338, template359, [
       (EN.Certificate.SharedKeys.v46057, maskMove644), (EN.Certificate.SharedKeys.v46156,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 210), mark210, mark210, template352, [
       (EN.Certificate.SharedKeys.v35566, maskMove556), (EN.Certificate.SharedKeys.v45046,
       maskMove1123)]⟩,
     ⟨(blockIndex 210), (blockIndex 211), mark210, mark211, template352, [
       (EN.Certificate.SharedKeys.v35567, maskMove556), (EN.Certificate.SharedKeys.v45048,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives10336

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10368


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 210), (blockIndex 212), mark210, mark212, template352, [
      (EN.Certificate.SharedKeys.v35568, maskMove557), (EN.Certificate.SharedKeys.v45047,
      maskMove1124)]⟩,
     ⟨(blockIndex 210), (blockIndex 213), mark210, mark213, template352, [
       (EN.Certificate.SharedKeys.v35570, maskMove556), (EN.Certificate.SharedKeys.v45049,
       maskMove1123)]⟩,
     ⟨(blockIndex 210), (blockIndex 214), mark210, mark214, template352, [
       (EN.Certificate.SharedKeys.v35569, maskMove557), (EN.Certificate.SharedKeys.v45051,
       maskMove1124)]⟩,
     ⟨(blockIndex 210), (blockIndex 229), mark210, mark229, template353, [
       (EN.Certificate.SharedKeys.v41105, maskMove566), (EN.Certificate.SharedKeys.v45283,
       maskMove1140)]⟩,
     ⟨(blockIndex 210), (blockIndex 230), mark210, mark230, template353, [
       (EN.Certificate.SharedKeys.v41107, maskMove566), (EN.Certificate.SharedKeys.v45285,
       maskMove1139)]⟩,
     ⟨(blockIndex 210), (blockIndex 231), mark210, mark231, template353, [
       (EN.Certificate.SharedKeys.v41107, maskMove567), (EN.Certificate.SharedKeys.v45285,
       maskMove1140)]⟩,
     ⟨(blockIndex 210), (blockIndex 232), mark210, mark232, template353, [
       (EN.Certificate.SharedKeys.v41106, maskMove567), (EN.Certificate.SharedKeys.v45284,
       maskMove1140)]⟩,
     ⟨(blockIndex 210), (blockIndex 233), mark210, mark233, template353, [
       (EN.Certificate.SharedKeys.v41108, maskMove566), (EN.Certificate.SharedKeys.v45287,
       maskMove1139)]⟩,
     ⟨(blockIndex 210), (blockIndex 234), mark210, mark234, template354, [
       (EN.Certificate.SharedKeys.v41265, maskMove573), (EN.Certificate.SharedKeys.v45461,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 235), mark210, mark235, template354, [
       (EN.Certificate.SharedKeys.v41281, maskMove573), (EN.Certificate.SharedKeys.v45474,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 236), mark210, mark236, template354, [
       (EN.Certificate.SharedKeys.v41284, maskMove573), (EN.Certificate.SharedKeys.v45507,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 237), mark210, mark237, template354, [
       (EN.Certificate.SharedKeys.v41282, maskMove573), (EN.Certificate.SharedKeys.v45497,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 238), mark210, mark238, template354, [
       (EN.Certificate.SharedKeys.v41277, maskMove573), (EN.Certificate.SharedKeys.v45516,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 239), mark210, mark239, template354, [
       (EN.Certificate.SharedKeys.v41280, maskMove573), (EN.Certificate.SharedKeys.v45519,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 240), mark210, mark240, template354, [
       (EN.Certificate.SharedKeys.v41278, maskMove573), (EN.Certificate.SharedKeys.v45517,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 241), mark210, mark241, template354, [
       (EN.Certificate.SharedKeys.v41286, maskMove573), (EN.Certificate.SharedKeys.v45521,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 242), mark210, mark242, template354, [
       (EN.Certificate.SharedKeys.v41285, maskMove573), (EN.Certificate.SharedKeys.v45520,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 243), mark210, mark243, template354, [
       (EN.Certificate.SharedKeys.v41287, maskMove573), (EN.Certificate.SharedKeys.v45523,
       maskMove1152)]⟩,
     ⟨(blockIndex 210), (blockIndex 244), mark210, mark244, template355, [
       (EN.Certificate.SharedKeys.v41734, maskMove575), (EN.Certificate.SharedKeys.v45567,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 245), mark210, mark245, template355, [
       (EN.Certificate.SharedKeys.v41747, maskMove575), (EN.Certificate.SharedKeys.v45580,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 246), mark210, mark246, template355, [
       (EN.Certificate.SharedKeys.v41789, maskMove575), (EN.Certificate.SharedKeys.v45597,
       maskMove1156)]⟩,
     ⟨(blockIndex 210), (blockIndex 247), mark210, mark247, template355, [
       (EN.Certificate.SharedKeys.v41759, maskMove575), (EN.Certificate.SharedKeys.v45591,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 248), mark210, mark248, template355, [
       (EN.Certificate.SharedKeys.v41770, maskMove575), (EN.Certificate.SharedKeys.v45573,
       maskMove1156)]⟩,
     ⟨(blockIndex 210), (blockIndex 249), mark210, mark249, template355, [
       (EN.Certificate.SharedKeys.v41797, maskMove575), (EN.Certificate.SharedKeys.v45600,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 250), mark210, mark250, template355, [
       (EN.Certificate.SharedKeys.v41800, maskMove575), (EN.Certificate.SharedKeys.v45603,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 251), mark210, mark251, template355, [
       (EN.Certificate.SharedKeys.v41798, maskMove575), (EN.Certificate.SharedKeys.v45601,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 252), mark210, mark252, template355, [
       (EN.Certificate.SharedKeys.v41802, maskMove575), (EN.Certificate.SharedKeys.v45605,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 253), mark210, mark253, template355, [
       (EN.Certificate.SharedKeys.v41801, maskMove575), (EN.Certificate.SharedKeys.v45604,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 254), mark210, mark254, template355, [
       (EN.Certificate.SharedKeys.v41803, maskMove575), (EN.Certificate.SharedKeys.v45607,
       maskMove1155)]⟩,
     ⟨(blockIndex 210), (blockIndex 269), mark210, mark269, template360, [
       (EN.Certificate.SharedKeys.v41115, maskMove590), (EN.Certificate.SharedKeys.v45292,
       maskMove1179)]⟩,
     ⟨(blockIndex 210), (blockIndex 271), mark210, mark271, template360, [
       (EN.Certificate.SharedKeys.v41116, maskMove590), (EN.Certificate.SharedKeys.v45293,
       maskMove1180)]⟩,
     ⟨(blockIndex 210), (blockIndex 272), mark210, mark272, template360, [
       (EN.Certificate.SharedKeys.v41112, maskMove591), (EN.Certificate.SharedKeys.v45291,
       maskMove1180)]⟩] (by checked_rfl)

end Representatives10368

namespace Representatives10400


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 210), (blockIndex 273), mark210, mark273, template360, [
      (EN.Certificate.SharedKeys.v41117, maskMove590), (EN.Certificate.SharedKeys.v45294,
      maskMove1179)]⟩,
     ⟨(blockIndex 210), (blockIndex 274), mark210, mark274, template361, [
       (EN.Certificate.SharedKeys.v41268, maskMove601), (EN.Certificate.SharedKeys.v45464,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 275), mark210, mark275, template361, [
       (EN.Certificate.SharedKeys.v41314, maskMove601), (EN.Certificate.SharedKeys.v45510,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 276), mark210, mark276, template361, [
       (EN.Certificate.SharedKeys.v41311, maskMove601), (EN.Certificate.SharedKeys.v45477,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 277), mark210, mark277, template361, [
       (EN.Certificate.SharedKeys.v41312, maskMove601), (EN.Certificate.SharedKeys.v45500,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 278), mark210, mark278, template361, [
       (EN.Certificate.SharedKeys.v41310, maskMove601), (EN.Certificate.SharedKeys.v45540,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 279), mark210, mark279, template361, [
       (EN.Certificate.SharedKeys.v41280, maskMove601), (EN.Certificate.SharedKeys.v45519,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 280), mark210, mark280, template361, [
       (EN.Certificate.SharedKeys.v41291, maskMove601), (EN.Certificate.SharedKeys.v45527,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 281), mark210, mark281, template361, [
       (EN.Certificate.SharedKeys.v41316, maskMove601), (EN.Certificate.SharedKeys.v45542,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 282), mark210, mark282, template361, [
       (EN.Certificate.SharedKeys.v41315, maskMove601), (EN.Certificate.SharedKeys.v45541,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 283), mark210, mark283, template361, [
       (EN.Certificate.SharedKeys.v41317, maskMove601), (EN.Certificate.SharedKeys.v45544,
       maskMove1192)]⟩,
     ⟨(blockIndex 210), (blockIndex 284), mark210, mark284, template362, [
       (EN.Certificate.SharedKeys.v41737, maskMove603), (EN.Certificate.SharedKeys.v45570,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 285), mark210, mark285, template362, [
       (EN.Certificate.SharedKeys.v41792, maskMove603), (EN.Certificate.SharedKeys.v45598,
       maskMove1196)]⟩,
     ⟨(blockIndex 210), (blockIndex 286), mark210, mark286, template362, [
       (EN.Certificate.SharedKeys.v41750, maskMove603), (EN.Certificate.SharedKeys.v45583,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 287), mark210, mark287, template362, [
       (EN.Certificate.SharedKeys.v41762, maskMove603), (EN.Certificate.SharedKeys.v45594,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 288), mark210, mark288, template362, [
       (EN.Certificate.SharedKeys.v41773, maskMove603), (EN.Certificate.SharedKeys.v45574,
       maskMove1196)]⟩,
     ⟨(blockIndex 210), (blockIndex 289), mark210, mark289, template362, [
       (EN.Certificate.SharedKeys.v41818, maskMove603), (EN.Certificate.SharedKeys.v45619,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 290), mark210, mark290, template362, [
       (EN.Certificate.SharedKeys.v41800, maskMove603), (EN.Certificate.SharedKeys.v45603,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 291), mark210, mark291, template362, [
       (EN.Certificate.SharedKeys.v41807, maskMove603), (EN.Certificate.SharedKeys.v45611,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 292), mark210, mark292, template362, [
       (EN.Certificate.SharedKeys.v41820, maskMove603), (EN.Certificate.SharedKeys.v45620,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 293), mark210, mark293, template362, [
       (EN.Certificate.SharedKeys.v41819, maskMove603), (EN.Certificate.SharedKeys.v45617,
       maskMove1196)]⟩,
     ⟨(blockIndex 210), (blockIndex 294), mark210, mark294, template362, [
       (EN.Certificate.SharedKeys.v41821, maskMove603), (EN.Certificate.SharedKeys.v45621,
       maskMove1195)]⟩,
     ⟨(blockIndex 210), (blockIndex 295), mark210, mark295, template356, [
       (EN.Certificate.SharedKeys.v45629, maskMove616), (EN.Certificate.SharedKeys.v45903,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 296), mark210, mark296, template356, [
       (EN.Certificate.SharedKeys.v45647, maskMove616), (EN.Certificate.SharedKeys.v45914,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 297), mark210, mark297, template356, [
       (EN.Certificate.SharedKeys.v45648, maskMove617), (EN.Certificate.SharedKeys.v45915,
       maskMove1210)]⟩,
     ⟨(blockIndex 210), (blockIndex 298), mark210, mark298, template356, [
       (EN.Certificate.SharedKeys.v45638, maskMove616), (EN.Certificate.SharedKeys.v45923,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 299), mark210, mark299, template356, [
       (EN.Certificate.SharedKeys.v45662, maskMove616), (EN.Certificate.SharedKeys.v45952,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 300), mark210, mark300, template356, [
       (EN.Certificate.SharedKeys.v45663, maskMove616), (EN.Certificate.SharedKeys.v45953,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 301), mark210, mark301, template356, [
       (EN.Certificate.SharedKeys.v45669, maskMove616), (EN.Certificate.SharedKeys.v45954,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 302), mark210, mark302, template356, [
       (EN.Certificate.SharedKeys.v45667, maskMove616), (EN.Certificate.SharedKeys.v45937,
       maskMove1209)]⟩,
     ⟨(blockIndex 210), (blockIndex 303), mark210, mark303, template356, [
       (EN.Certificate.SharedKeys.v45668, maskMove616), (EN.Certificate.SharedKeys.v45938,
       maskMove1210)]⟩,
     ⟨(blockIndex 210), (blockIndex 304), mark210, mark304, template356, [
       (EN.Certificate.SharedKeys.v45665, maskMove616), (EN.Certificate.SharedKeys.v45943,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives10400

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10432


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 210), (blockIndex 305), mark210, mark305, template357, [
      (EN.Certificate.SharedKeys.v45691, maskMove620), (EN.Certificate.SharedKeys.v45987,
      maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 306), mark210, mark306, template357, [
       (EN.Certificate.SharedKeys.v45708, maskMove620), (EN.Certificate.SharedKeys.v45998,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 307), mark210, mark307, template357, [
       (EN.Certificate.SharedKeys.v45709, maskMove621), (EN.Certificate.SharedKeys.v45999,
       maskMove1214)]⟩,
     ⟨(blockIndex 210), (blockIndex 308), mark210, mark308, template357, [
       (EN.Certificate.SharedKeys.v45700, maskMove620), (EN.Certificate.SharedKeys.v46007,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 309), mark210, mark309, template357, [
       (EN.Certificate.SharedKeys.v45695, maskMove622), (EN.Certificate.SharedKeys.v45966,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 310), mark210, mark310, template357, [
       (EN.Certificate.SharedKeys.v45713, maskMove620), (EN.Certificate.SharedKeys.v46036,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 311), mark210, mark311, template357, [
       (EN.Certificate.SharedKeys.v45714, maskMove620), (EN.Certificate.SharedKeys.v46037,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 312), mark210, mark312, template357, [
       (EN.Certificate.SharedKeys.v45720, maskMove620), (EN.Certificate.SharedKeys.v46038,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 313), mark210, mark313, template357, [
       (EN.Certificate.SharedKeys.v45718, maskMove620), (EN.Certificate.SharedKeys.v46021,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 314), mark210, mark314, template357, [
       (EN.Certificate.SharedKeys.v45719, maskMove620), (EN.Certificate.SharedKeys.v46022,
       maskMove1214)]⟩,
     ⟨(blockIndex 210), (blockIndex 315), mark210, mark315, template357, [
       (EN.Certificate.SharedKeys.v45716, maskMove620), (EN.Certificate.SharedKeys.v46027,
       maskMove1213)]⟩,
     ⟨(blockIndex 210), (blockIndex 316), mark210, mark316, template358, [
       (EN.Certificate.SharedKeys.v45814, maskMove637), (EN.Certificate.SharedKeys.v46110,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 317), mark210, mark317, template358, [
       (EN.Certificate.SharedKeys.v45837, maskMove637), (EN.Certificate.SharedKeys.v46120,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 318), mark210, mark318, template358, [
       (EN.Certificate.SharedKeys.v45838, maskMove637), (EN.Certificate.SharedKeys.v46121,
       maskMove1234)]⟩,
     ⟨(blockIndex 210), (blockIndex 319), mark210, mark319, template358, [
       (EN.Certificate.SharedKeys.v45836, maskMove637), (EN.Certificate.SharedKeys.v46127,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 320), mark210, mark320, template358, [
       (EN.Certificate.SharedKeys.v45833, maskMove637), (EN.Certificate.SharedKeys.v46136,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 321), mark210, mark321, template358, [
       (EN.Certificate.SharedKeys.v45834, maskMove637), (EN.Certificate.SharedKeys.v46137,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 322), mark210, mark322, template358, [
       (EN.Certificate.SharedKeys.v45824, maskMove637), (EN.Certificate.SharedKeys.v46110,
       maskMove1235)]⟩,
     ⟨(blockIndex 210), (blockIndex 323), mark210, mark323, template358, [
       (EN.Certificate.SharedKeys.v45844, maskMove637), (EN.Certificate.SharedKeys.v46138,
       maskMove1233)]⟩,
     ⟨(blockIndex 210), (blockIndex 324), mark210, mark324, template358, [
       (EN.Certificate.SharedKeys.v45842, maskMove637), (EN.Certificate.SharedKeys.v46120,
       maskMove1235)]⟩,
     ⟨(blockIndex 210), (blockIndex 325), mark210, mark325, template358, [
       (EN.Certificate.SharedKeys.v45843, maskMove637), (EN.Certificate.SharedKeys.v46121,
       maskMove1236)]⟩,
     ⟨(blockIndex 210), (blockIndex 326), mark210, mark326, template358, [
       (EN.Certificate.SharedKeys.v45840, maskMove637), (EN.Certificate.SharedKeys.v46127,
       maskMove1235)]⟩,
     ⟨(blockIndex 210), (blockIndex 327), mark210, mark327, template359, [
       (EN.Certificate.SharedKeys.v46046, maskMove642), (EN.Certificate.SharedKeys.v46169,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 328), mark210, mark328, template359, [
       (EN.Certificate.SharedKeys.v46065, maskMove642), (EN.Certificate.SharedKeys.v46179,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 329), mark210, mark329, template359, [
       (EN.Certificate.SharedKeys.v46066, maskMove643), (EN.Certificate.SharedKeys.v46180,
       maskMove1242)]⟩,
     ⟨(blockIndex 210), (blockIndex 330), mark210, mark330, template359, [
       (EN.Certificate.SharedKeys.v46056, maskMove642), (EN.Certificate.SharedKeys.v46186,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 331), mark210, mark331, template359, [
       (EN.Certificate.SharedKeys.v46050, maskMove644), (EN.Certificate.SharedKeys.v46147,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 332), mark210, mark332, template359, [
       (EN.Certificate.SharedKeys.v46075, maskMove642), (EN.Certificate.SharedKeys.v46195,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 333), mark210, mark333, template359, [
       (EN.Certificate.SharedKeys.v46076, maskMove642), (EN.Certificate.SharedKeys.v46196,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 334), mark210, mark334, template359, [
       (EN.Certificate.SharedKeys.v46071, maskMove642), (EN.Certificate.SharedKeys.v46169,
       maskMove1243)]⟩,
     ⟨(blockIndex 210), (blockIndex 335), mark210, mark335, template359, [
       (EN.Certificate.SharedKeys.v46082, maskMove642), (EN.Certificate.SharedKeys.v46197,
       maskMove1241)]⟩,
     ⟨(blockIndex 210), (blockIndex 336), mark210, mark336, template359, [
       (EN.Certificate.SharedKeys.v46080, maskMove642), (EN.Certificate.SharedKeys.v46179,
       maskMove1243)]⟩] (by checked_rfl)

end Representatives10432

namespace Representatives10464


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 210), (blockIndex 337), mark210, mark337, template359, [
      (EN.Certificate.SharedKeys.v46081, maskMove642), (EN.Certificate.SharedKeys.v46180,
      maskMove1244)]⟩,
     ⟨(blockIndex 210), (blockIndex 338), mark210, mark338, template359, [
       (EN.Certificate.SharedKeys.v46078, maskMove642), (EN.Certificate.SharedKeys.v46186,
       maskMove1243)]⟩,
     ⟨(blockIndex 212), (blockIndex 212), mark212, mark212, template352, [
       (EN.Certificate.SharedKeys.v35572, maskMove556), (EN.Certificate.SharedKeys.v45053,
       maskMove1123)]⟩,
     ⟨(blockIndex 212), (blockIndex 213), mark212, mark213, template352, [
       (EN.Certificate.SharedKeys.v35575, maskMove556), (EN.Certificate.SharedKeys.v45054,
       maskMove1123)]⟩,
     ⟨(blockIndex 212), (blockIndex 214), mark212, mark214, template352, [
       (EN.Certificate.SharedKeys.v35574, maskMove556), (EN.Certificate.SharedKeys.v45057,
       maskMove1123)]⟩,
     ⟨(blockIndex 212), (blockIndex 230), mark212, mark230, template353, [
       (EN.Certificate.SharedKeys.v41110, maskMove566), (EN.Certificate.SharedKeys.v45289,
       maskMove1139)]⟩,
     ⟨(blockIndex 212), (blockIndex 232), mark212, mark232, template353, [
       (EN.Certificate.SharedKeys.v41111, maskMove566), (EN.Certificate.SharedKeys.v45290,
       maskMove1140)]⟩,
     ⟨(blockIndex 212), (blockIndex 233), mark212, mark233, template353, [
       (EN.Certificate.SharedKeys.v41113, maskMove566), (EN.Certificate.SharedKeys.v45291,
       maskMove1142)]⟩,
     ⟨(blockIndex 212), (blockIndex 234), mark212, mark234, template354, [
       (EN.Certificate.SharedKeys.v41267, maskMove573), (EN.Certificate.SharedKeys.v45463,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 235), mark212, mark235, template354, [
       (EN.Certificate.SharedKeys.v41302, maskMove573), (EN.Certificate.SharedKeys.v45476,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 236), mark212, mark236, template354, [
       (EN.Certificate.SharedKeys.v41305, maskMove573), (EN.Certificate.SharedKeys.v45509,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 237), mark212, mark237, template354, [
       (EN.Certificate.SharedKeys.v41303, maskMove573), (EN.Certificate.SharedKeys.v45499,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 238), mark212, mark238, template354, [
       (EN.Certificate.SharedKeys.v41279, maskMove573), (EN.Certificate.SharedKeys.v45518,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 239), mark212, mark239, template354, [
       (EN.Certificate.SharedKeys.v41301, maskMove573), (EN.Certificate.SharedKeys.v45534,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 240), mark212, mark240, template354, [
       (EN.Certificate.SharedKeys.v41290, maskMove573), (EN.Certificate.SharedKeys.v45526,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 241), mark212, mark241, template354, [
       (EN.Certificate.SharedKeys.v41307, maskMove573), (EN.Certificate.SharedKeys.v45536,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 242), mark212, mark242, template354, [
       (EN.Certificate.SharedKeys.v41306, maskMove573), (EN.Certificate.SharedKeys.v45535,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 243), mark212, mark243, template354, [
       (EN.Certificate.SharedKeys.v41308, maskMove573), (EN.Certificate.SharedKeys.v45538,
       maskMove1152)]⟩,
     ⟨(blockIndex 212), (blockIndex 244), mark212, mark244, template355, [
       (EN.Certificate.SharedKeys.v41736, maskMove575), (EN.Certificate.SharedKeys.v45569,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 245), mark212, mark245, template355, [
       (EN.Certificate.SharedKeys.v41749, maskMove575), (EN.Certificate.SharedKeys.v45582,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 246), mark212, mark246, template355, [
       (EN.Certificate.SharedKeys.v41791, maskMove575), (EN.Certificate.SharedKeys.v45595,
       maskMove1156)]⟩,
     ⟨(blockIndex 212), (blockIndex 247), mark212, mark247, template355, [
       (EN.Certificate.SharedKeys.v41761, maskMove575), (EN.Certificate.SharedKeys.v45593,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 248), mark212, mark248, template355, [
       (EN.Certificate.SharedKeys.v41772, maskMove575), (EN.Certificate.SharedKeys.v45571,
       maskMove1156)]⟩,
     ⟨(blockIndex 212), (blockIndex 249), mark212, mark249, template355, [
       (EN.Certificate.SharedKeys.v41799, maskMove575), (EN.Certificate.SharedKeys.v45602,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 250), mark212, mark250, template355, [
       (EN.Certificate.SharedKeys.v41813, maskMove575), (EN.Certificate.SharedKeys.v45614,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 251), mark212, mark251, template355, [
       (EN.Certificate.SharedKeys.v41806, maskMove575), (EN.Certificate.SharedKeys.v45610,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 252), mark212, mark252, template355, [
       (EN.Certificate.SharedKeys.v41815, maskMove575), (EN.Certificate.SharedKeys.v45616,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 253), mark212, mark253, template355, [
       (EN.Certificate.SharedKeys.v41814, maskMove575), (EN.Certificate.SharedKeys.v45615,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 254), mark212, mark254, template355, [
       (EN.Certificate.SharedKeys.v41816, maskMove575), (EN.Certificate.SharedKeys.v45617,
       maskMove1155)]⟩,
     ⟨(blockIndex 212), (blockIndex 295), mark212, mark295, template356, [
       (EN.Certificate.SharedKeys.v45630, maskMove616), (EN.Certificate.SharedKeys.v45901,
       maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 296), mark212, mark296, template356, [
       (EN.Certificate.SharedKeys.v45649, maskMove616), (EN.Certificate.SharedKeys.v45912,
       maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 298), mark212, mark298, template356, [
       (EN.Certificate.SharedKeys.v45639, maskMove616), (EN.Certificate.SharedKeys.v45921,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives10464

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10496


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 299), mark212, mark299, template356, [
      (EN.Certificate.SharedKeys.v45664, maskMove616), (EN.Certificate.SharedKeys.v45947,
      maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 301), mark212, mark301, template356, [
       (EN.Certificate.SharedKeys.v45674, maskMove616), (EN.Certificate.SharedKeys.v45948,
       maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 302), mark212, mark302, template356, [
       (EN.Certificate.SharedKeys.v45673, maskMove616), (EN.Certificate.SharedKeys.v45935,
       maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 304), mark212, mark304, template356, [
       (EN.Certificate.SharedKeys.v45671, maskMove616), (EN.Certificate.SharedKeys.v45941,
       maskMove1209)]⟩,
     ⟨(blockIndex 212), (blockIndex 305), mark212, mark305, template357, [
       (EN.Certificate.SharedKeys.v45692, maskMove620), (EN.Certificate.SharedKeys.v45985,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 306), mark212, mark306, template357, [
       (EN.Certificate.SharedKeys.v45710, maskMove620), (EN.Certificate.SharedKeys.v45996,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 308), mark212, mark308, template357, [
       (EN.Certificate.SharedKeys.v45701, maskMove620), (EN.Certificate.SharedKeys.v46005,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 309), mark212, mark309, template357, [
       (EN.Certificate.SharedKeys.v45693, maskMove622), (EN.Certificate.SharedKeys.v45964,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 310), mark212, mark310, template357, [
       (EN.Certificate.SharedKeys.v45715, maskMove620), (EN.Certificate.SharedKeys.v46031,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 312), mark212, mark312, template357, [
       (EN.Certificate.SharedKeys.v45724, maskMove620), (EN.Certificate.SharedKeys.v46032,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 313), mark212, mark313, template357, [
       (EN.Certificate.SharedKeys.v45716, maskMove622), (EN.Certificate.SharedKeys.v46019,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 315), mark212, mark315, template357, [
       (EN.Certificate.SharedKeys.v45722, maskMove620), (EN.Certificate.SharedKeys.v46025,
       maskMove1213)]⟩,
     ⟨(blockIndex 212), (blockIndex 316), mark212, mark316, template358, [
       (EN.Certificate.SharedKeys.v45815, maskMove637), (EN.Certificate.SharedKeys.v46108,
       maskMove1233)]⟩,
     ⟨(blockIndex 212), (blockIndex 317), mark212, mark317, template358, [
       (EN.Certificate.SharedKeys.v45847, maskMove637), (EN.Certificate.SharedKeys.v46118,
       maskMove1233)]⟩,
     ⟨(blockIndex 212), (blockIndex 319), mark212, mark319, template358, [
       (EN.Certificate.SharedKeys.v45846, maskMove637), (EN.Certificate.SharedKeys.v46125,
       maskMove1233)]⟩,
     ⟨(blockIndex 212), (blockIndex 320), mark212, mark320, template358, [
       (EN.Certificate.SharedKeys.v45835, maskMove637), (EN.Certificate.SharedKeys.v46131,
       maskMove1233)]⟩,
     ⟨(blockIndex 212), (blockIndex 322), mark212, mark322, template358, [
       (EN.Certificate.SharedKeys.v45825, maskMove637), (EN.Certificate.SharedKeys.v46108,
       maskMove1235)]⟩,
     ⟨(blockIndex 212), (blockIndex 323), mark212, mark323, template358, [
       (EN.Certificate.SharedKeys.v45852, maskMove637), (EN.Certificate.SharedKeys.v46132,
       maskMove1233)]⟩,
     ⟨(blockIndex 212), (blockIndex 324), mark212, mark324, template358, [
       (EN.Certificate.SharedKeys.v45851, maskMove637), (EN.Certificate.SharedKeys.v46118,
       maskMove1235)]⟩,
     ⟨(blockIndex 212), (blockIndex 326), mark212, mark326, template358, [
       (EN.Certificate.SharedKeys.v45849, maskMove637), (EN.Certificate.SharedKeys.v46125,
       maskMove1235)]⟩,
     ⟨(blockIndex 212), (blockIndex 327), mark212, mark327, template359, [
       (EN.Certificate.SharedKeys.v46047, maskMove642), (EN.Certificate.SharedKeys.v46167,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 328), mark212, mark328, template359, [
       (EN.Certificate.SharedKeys.v46067, maskMove642), (EN.Certificate.SharedKeys.v46177,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 330), mark212, mark330, template359, [
       (EN.Certificate.SharedKeys.v46057, maskMove642), (EN.Certificate.SharedKeys.v46184,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 331), mark212, mark331, template359, [
       (EN.Certificate.SharedKeys.v46048, maskMove644), (EN.Certificate.SharedKeys.v46145,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 332), mark212, mark332, template359, [
       (EN.Certificate.SharedKeys.v46077, maskMove642), (EN.Certificate.SharedKeys.v46190,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 334), mark212, mark334, template359, [
       (EN.Certificate.SharedKeys.v46072, maskMove642), (EN.Certificate.SharedKeys.v46167,
       maskMove1243)]⟩,
     ⟨(blockIndex 212), (blockIndex 335), mark212, mark335, template359, [
       (EN.Certificate.SharedKeys.v46086, maskMove642), (EN.Certificate.SharedKeys.v46191,
       maskMove1241)]⟩,
     ⟨(blockIndex 212), (blockIndex 336), mark212, mark336, template359, [
       (EN.Certificate.SharedKeys.v46078, maskMove644), (EN.Certificate.SharedKeys.v46177,
       maskMove1243)]⟩,
     ⟨(blockIndex 212), (blockIndex 338), mark212, mark338, template359, [
       (EN.Certificate.SharedKeys.v46084, maskMove642), (EN.Certificate.SharedKeys.v46184,
       maskMove1243)]⟩,
     ⟨(blockIndex 213), (blockIndex 213), mark213, mark213, template352, [
       (EN.Certificate.SharedKeys.v35579, maskMove556), (EN.Certificate.SharedKeys.v45058,
       maskMove1123)]⟩,
     ⟨(blockIndex 213), (blockIndex 214), mark213, mark214, template352, [
       (EN.Certificate.SharedKeys.v35578, maskMove557), (EN.Certificate.SharedKeys.v45060,
       maskMove1124)]⟩,
     ⟨(blockIndex 213), (blockIndex 230), mark213, mark230, template353, [
       (EN.Certificate.SharedKeys.v41116, maskMove566), (EN.Certificate.SharedKeys.v45293,
       maskMove1140)]⟩] (by checked_rfl)

end Representatives10496

namespace Representatives10528


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 213), (blockIndex 233), mark213, mark233, template353, [
      (EN.Certificate.SharedKeys.v41118, maskMove567), (EN.Certificate.SharedKeys.v45295,
      maskMove1140)]⟩,
     ⟨(blockIndex 213), (blockIndex 234), mark213, mark234, template354, [
       (EN.Certificate.SharedKeys.v41274, maskMove573), (EN.Certificate.SharedKeys.v45466,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 235), mark213, mark235, template354, [
       (EN.Certificate.SharedKeys.v41324, maskMove573), (EN.Certificate.SharedKeys.v45479,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 236), mark213, mark236, template354, [
       (EN.Certificate.SharedKeys.v41342, maskMove573), (EN.Certificate.SharedKeys.v45512,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 237), mark213, mark237, template354, [
       (EN.Certificate.SharedKeys.v41331, maskMove573), (EN.Certificate.SharedKeys.v45502,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 238), mark213, mark238, template354, [
       (EN.Certificate.SharedKeys.v41286, maskMove573), (EN.Certificate.SharedKeys.v45521,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 239), mark213, mark239, template354, [
       (EN.Certificate.SharedKeys.v41316, maskMove573), (EN.Certificate.SharedKeys.v45542,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 240), mark213, mark240, template354, [
       (EN.Certificate.SharedKeys.v41297, maskMove573), (EN.Certificate.SharedKeys.v45529,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 241), mark213, mark241, template354, [
       (EN.Certificate.SharedKeys.v41349, maskMove573), (EN.Certificate.SharedKeys.v45551,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 242), mark213, mark242, template354, [
       (EN.Certificate.SharedKeys.v41346, maskMove573), (EN.Certificate.SharedKeys.v45547,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 243), mark213, mark243, template354, [
       (EN.Certificate.SharedKeys.v41350, maskMove573), (EN.Certificate.SharedKeys.v45553,
       maskMove1152)]⟩,
     ⟨(blockIndex 213), (blockIndex 244), mark213, mark244, template355, [
       (EN.Certificate.SharedKeys.v41739, maskMove575), (EN.Certificate.SharedKeys.v45572,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 245), mark213, mark245, template355, [
       (EN.Certificate.SharedKeys.v41752, maskMove575), (EN.Certificate.SharedKeys.v45585,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 246), mark213, mark246, template355, [
       (EN.Certificate.SharedKeys.v41794, maskMove575), (EN.Certificate.SharedKeys.v45599,
       maskMove1156)]⟩,
     ⟨(blockIndex 213), (blockIndex 247), mark213, mark247, template355, [
       (EN.Certificate.SharedKeys.v41764, maskMove575), (EN.Certificate.SharedKeys.v45596,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 248), mark213, mark248, template355, [
       (EN.Certificate.SharedKeys.v41775, maskMove575), (EN.Certificate.SharedKeys.v45575,
       maskMove1156)]⟩,
     ⟨(blockIndex 213), (blockIndex 249), mark213, mark249, template355, [
       (EN.Certificate.SharedKeys.v41802, maskMove575), (EN.Certificate.SharedKeys.v45605,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 250), mark213, mark250, template355, [
       (EN.Certificate.SharedKeys.v41820, maskMove575), (EN.Certificate.SharedKeys.v45620,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 251), mark213, mark251, template355, [
       (EN.Certificate.SharedKeys.v41809, maskMove575), (EN.Certificate.SharedKeys.v45612,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 252), mark213, mark252, template355, [
       (EN.Certificate.SharedKeys.v41827, maskMove575), (EN.Certificate.SharedKeys.v45623,
       maskMove1155)]⟩,
     ⟨(blockIndex 213), (blockIndex 253), mark213, mark253, template355, [
       (EN.Certificate.SharedKeys.v41824, maskMove575), (EN.Certificate.SharedKeys.v45618,
       maskMove1156)]⟩,
     ⟨(blockIndex 213), (blockIndex 254), mark213, mark254, template355, [
       (EN.Certificate.SharedKeys.v41828, maskMove575), (EN.Certificate.SharedKeys.v45622,
       maskMove1156)]⟩,
     ⟨(blockIndex 213), (blockIndex 295), mark213, mark295, template356, [
       (EN.Certificate.SharedKeys.v45634, maskMove616), (EN.Certificate.SharedKeys.v45904,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 296), mark213, mark296, template356, [
       (EN.Certificate.SharedKeys.v45654, maskMove616), (EN.Certificate.SharedKeys.v45916,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 298), mark213, mark298, template356, [
       (EN.Certificate.SharedKeys.v45643, maskMove616), (EN.Certificate.SharedKeys.v45924,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 299), mark213, mark299, template356, [
       (EN.Certificate.SharedKeys.v45669, maskMove616), (EN.Certificate.SharedKeys.v45954,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 301), mark213, mark301, template356, [
       (EN.Certificate.SharedKeys.v45685, maskMove616), (EN.Certificate.SharedKeys.v45955,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 302), mark213, mark302, template356, [
       (EN.Certificate.SharedKeys.v45684, maskMove616), (EN.Certificate.SharedKeys.v45939,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 304), mark213, mark304, template356, [
       (EN.Certificate.SharedKeys.v45678, maskMove616), (EN.Certificate.SharedKeys.v45944,
       maskMove1209)]⟩,
     ⟨(blockIndex 213), (blockIndex 305), mark213, mark305, template357, [
       (EN.Certificate.SharedKeys.v45696, maskMove620), (EN.Certificate.SharedKeys.v45988,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 306), mark213, mark306, template357, [
       (EN.Certificate.SharedKeys.v45712, maskMove620), (EN.Certificate.SharedKeys.v46000,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 308), mark213, mark308, template357, [
       (EN.Certificate.SharedKeys.v45705, maskMove620), (EN.Certificate.SharedKeys.v46008,
       maskMove1213)]⟩] (by checked_rfl)

end Representatives10528

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10560


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 213), (blockIndex 309), mark213, mark309, template357, [
      (EN.Certificate.SharedKeys.v45696, maskMove622), (EN.Certificate.SharedKeys.v45967,
      maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 310), mark213, mark310, template357, [
       (EN.Certificate.SharedKeys.v45720, maskMove620), (EN.Certificate.SharedKeys.v46038,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 312), mark213, mark312, template357, [
       (EN.Certificate.SharedKeys.v45727, maskMove620), (EN.Certificate.SharedKeys.v46039,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 313), mark213, mark313, template357, [
       (EN.Certificate.SharedKeys.v45720, maskMove622), (EN.Certificate.SharedKeys.v46023,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 315), mark213, mark315, template357, [
       (EN.Certificate.SharedKeys.v45724, maskMove622), (EN.Certificate.SharedKeys.v46028,
       maskMove1213)]⟩,
     ⟨(blockIndex 213), (blockIndex 316), mark213, mark316, template358, [
       (EN.Certificate.SharedKeys.v45822, maskMove637), (EN.Certificate.SharedKeys.v46111,
       maskMove1233)]⟩,
     ⟨(blockIndex 213), (blockIndex 317), mark213, mark317, template358, [
       (EN.Certificate.SharedKeys.v45867, maskMove637), (EN.Certificate.SharedKeys.v46122,
       maskMove1233)]⟩,
     ⟨(blockIndex 213), (blockIndex 319), mark213, mark319, template358, [
       (EN.Certificate.SharedKeys.v45859, maskMove637), (EN.Certificate.SharedKeys.v46128,
       maskMove1233)]⟩,
     ⟨(blockIndex 213), (blockIndex 320), mark213, mark320, template358, [
       (EN.Certificate.SharedKeys.v45844, maskMove637), (EN.Certificate.SharedKeys.v46138,
       maskMove1233)]⟩,
     ⟨(blockIndex 213), (blockIndex 322), mark213, mark322, template358, [
       (EN.Certificate.SharedKeys.v45832, maskMove637), (EN.Certificate.SharedKeys.v46111,
       maskMove1235)]⟩,
     ⟨(blockIndex 213), (blockIndex 323), mark213, mark323, template358, [
       (EN.Certificate.SharedKeys.v45883, maskMove637), (EN.Certificate.SharedKeys.v46139,
       maskMove1233)]⟩,
     ⟨(blockIndex 213), (blockIndex 324), mark213, mark324, template358, [
       (EN.Certificate.SharedKeys.v45882, maskMove637), (EN.Certificate.SharedKeys.v46122,
       maskMove1235)]⟩,
     ⟨(blockIndex 213), (blockIndex 326), mark213, mark326, template358, [
       (EN.Certificate.SharedKeys.v45876, maskMove637), (EN.Certificate.SharedKeys.v46128,
       maskMove1235)]⟩,
     ⟨(blockIndex 213), (blockIndex 327), mark213, mark327, template359, [
       (EN.Certificate.SharedKeys.v46051, maskMove642), (EN.Certificate.SharedKeys.v46170,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 328), mark213, mark328, template359, [
       (EN.Certificate.SharedKeys.v46069, maskMove642), (EN.Certificate.SharedKeys.v46181,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 330), mark213, mark330, template359, [
       (EN.Certificate.SharedKeys.v46061, maskMove642), (EN.Certificate.SharedKeys.v46187,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 331), mark213, mark331, template359, [
       (EN.Certificate.SharedKeys.v46051, maskMove644), (EN.Certificate.SharedKeys.v46148,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 332), mark213, mark332, template359, [
       (EN.Certificate.SharedKeys.v46082, maskMove642), (EN.Certificate.SharedKeys.v46197,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 334), mark213, mark334, template359, [
       (EN.Certificate.SharedKeys.v46074, maskMove642), (EN.Certificate.SharedKeys.v46170,
       maskMove1243)]⟩,
     ⟨(blockIndex 213), (blockIndex 335), mark213, mark335, template359, [
       (EN.Certificate.SharedKeys.v46089, maskMove642), (EN.Certificate.SharedKeys.v46198,
       maskMove1241)]⟩,
     ⟨(blockIndex 213), (blockIndex 336), mark213, mark336, template359, [
       (EN.Certificate.SharedKeys.v46082, maskMove644), (EN.Certificate.SharedKeys.v46181,
       maskMove1243)]⟩,
     ⟨(blockIndex 213), (blockIndex 338), mark213, mark338, template359, [
       (EN.Certificate.SharedKeys.v46086, maskMove644), (EN.Certificate.SharedKeys.v46187,
       maskMove1243)]⟩,
     ⟨(blockIndex 214), (blockIndex 214), mark214, mark214, template352, [
       (EN.Certificate.SharedKeys.v35577, maskMove556), (EN.Certificate.SharedKeys.v45064,
       maskMove1123)]⟩,
     ⟨(blockIndex 214), (blockIndex 233), mark214, mark233, template353, [
       (EN.Certificate.SharedKeys.v41120, maskMove566), (EN.Certificate.SharedKeys.v45293,
       maskMove1142)]⟩,
     ⟨(blockIndex 214), (blockIndex 234), mark214, mark234, template354, [
       (EN.Certificate.SharedKeys.v41276, maskMove573), (EN.Certificate.SharedKeys.v45469,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 235), mark214, mark235, template354, [
       (EN.Certificate.SharedKeys.v41326, maskMove573), (EN.Certificate.SharedKeys.v45482,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 236), mark214, mark236, template354, [
       (EN.Certificate.SharedKeys.v41344, maskMove573), (EN.Certificate.SharedKeys.v45515,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 237), mark214, mark237, template354, [
       (EN.Certificate.SharedKeys.v41333, maskMove573), (EN.Certificate.SharedKeys.v45505,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 238), mark214, mark238, template354, [
       (EN.Certificate.SharedKeys.v41288, maskMove573), (EN.Certificate.SharedKeys.v45524,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 239), mark214, mark239, template354, [
       (EN.Certificate.SharedKeys.v41318, maskMove573), (EN.Certificate.SharedKeys.v45545,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 240), mark214, mark240, template354, [
       (EN.Certificate.SharedKeys.v41299, maskMove573), (EN.Certificate.SharedKeys.v45532,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 241), mark214, mark241, template354, [
       (EN.Certificate.SharedKeys.v41351, maskMove573), (EN.Certificate.SharedKeys.v45554,
       maskMove1152)]⟩] (by checked_rfl)

end Representatives10560

namespace Representatives10592


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 214), (blockIndex 242), mark214, mark242, template354, [
      (EN.Certificate.SharedKeys.v41348, maskMove573), (EN.Certificate.SharedKeys.v45550,
      maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 243), mark214, mark243, template354, [
       (EN.Certificate.SharedKeys.v41353, maskMove573), (EN.Certificate.SharedKeys.v45559,
       maskMove1152)]⟩,
     ⟨(blockIndex 214), (blockIndex 244), mark214, mark244, template355, [
       (EN.Certificate.SharedKeys.v41741, maskMove575), (EN.Certificate.SharedKeys.v45575,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 245), mark214, mark245, template355, [
       (EN.Certificate.SharedKeys.v41754, maskMove575), (EN.Certificate.SharedKeys.v45588,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 246), mark214, mark246, template355, [
       (EN.Certificate.SharedKeys.v41796, maskMove575), (EN.Certificate.SharedKeys.v45596,
       maskMove1156)]⟩,
     ⟨(blockIndex 214), (blockIndex 247), mark214, mark247, template355, [
       (EN.Certificate.SharedKeys.v41766, maskMove575), (EN.Certificate.SharedKeys.v45599,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 248), mark214, mark248, template355, [
       (EN.Certificate.SharedKeys.v41777, maskMove575), (EN.Certificate.SharedKeys.v45572,
       maskMove1156)]⟩,
     ⟨(blockIndex 214), (blockIndex 249), mark214, mark249, template355, [
       (EN.Certificate.SharedKeys.v41804, maskMove575), (EN.Certificate.SharedKeys.v45608,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 250), mark214, mark250, template355, [
       (EN.Certificate.SharedKeys.v41822, maskMove575), (EN.Certificate.SharedKeys.v45622,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 251), mark214, mark251, template355, [
       (EN.Certificate.SharedKeys.v41811, maskMove575), (EN.Certificate.SharedKeys.v45612,
       maskMove1156)]⟩,
     ⟨(blockIndex 214), (blockIndex 252), mark214, mark252, template355, [
       (EN.Certificate.SharedKeys.v41829, maskMove575), (EN.Certificate.SharedKeys.v45624,
       maskMove1155)]⟩,
     ⟨(blockIndex 214), (blockIndex 253), mark214, mark253, template355, [
       (EN.Certificate.SharedKeys.v41826, maskMove575), (EN.Certificate.SharedKeys.v45616,
       maskMove1156)]⟩,
     ⟨(blockIndex 214), (blockIndex 254), mark214, mark254, template355, [
       (EN.Certificate.SharedKeys.v41831, maskMove575), (EN.Certificate.SharedKeys.v45620,
       maskMove1156)]⟩,
     ⟨(blockIndex 214), (blockIndex 295), mark214, mark295, template356, [
       (EN.Certificate.SharedKeys.v45632, maskMove616), (EN.Certificate.SharedKeys.v45902,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 296), mark214, mark296, template356, [
       (EN.Certificate.SharedKeys.v45651, maskMove616), (EN.Certificate.SharedKeys.v45913,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 298), mark214, mark298, template356, [
       (EN.Certificate.SharedKeys.v45641, maskMove616), (EN.Certificate.SharedKeys.v45922,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 299), mark214, mark299, template356, [
       (EN.Certificate.SharedKeys.v45666, maskMove616), (EN.Certificate.SharedKeys.v45950,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 301), mark214, mark301, template356, [
       (EN.Certificate.SharedKeys.v45681, maskMove616), (EN.Certificate.SharedKeys.v45951,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 302), mark214, mark302, template356, [
       (EN.Certificate.SharedKeys.v45680, maskMove616), (EN.Certificate.SharedKeys.v45936,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 304), mark214, mark304, template356, [
       (EN.Certificate.SharedKeys.v45676, maskMove616), (EN.Certificate.SharedKeys.v45942,
       maskMove1209)]⟩,
     ⟨(blockIndex 214), (blockIndex 305), mark214, mark305, template357, [
       (EN.Certificate.SharedKeys.v45694, maskMove620), (EN.Certificate.SharedKeys.v45986,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 306), mark214, mark306, template357, [
       (EN.Certificate.SharedKeys.v45711, maskMove620), (EN.Certificate.SharedKeys.v45997,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 308), mark214, mark308, template357, [
       (EN.Certificate.SharedKeys.v45703, maskMove620), (EN.Certificate.SharedKeys.v46006,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 309), mark214, mark309, template357, [
       (EN.Certificate.SharedKeys.v45694, maskMove622), (EN.Certificate.SharedKeys.v45965,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 310), mark214, mark310, template357, [
       (EN.Certificate.SharedKeys.v45717, maskMove620), (EN.Certificate.SharedKeys.v46034,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 312), mark214, mark312, template357, [
       (EN.Certificate.SharedKeys.v45726, maskMove620), (EN.Certificate.SharedKeys.v46035,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 313), mark214, mark313, template357, [
       (EN.Certificate.SharedKeys.v45717, maskMove622), (EN.Certificate.SharedKeys.v46020,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 315), mark214, mark315, template357, [
       (EN.Certificate.SharedKeys.v45723, maskMove622), (EN.Certificate.SharedKeys.v46026,
       maskMove1213)]⟩,
     ⟨(blockIndex 214), (blockIndex 316), mark214, mark316, template358, [
       (EN.Certificate.SharedKeys.v45820, maskMove637), (EN.Certificate.SharedKeys.v46109,
       maskMove1233)]⟩,
     ⟨(blockIndex 214), (blockIndex 317), mark214, mark317, template358, [
       (EN.Certificate.SharedKeys.v45864, maskMove637), (EN.Certificate.SharedKeys.v46119,
       maskMove1233)]⟩,
     ⟨(blockIndex 214), (blockIndex 319), mark214, mark319, template358, [
       (EN.Certificate.SharedKeys.v45857, maskMove637), (EN.Certificate.SharedKeys.v46126,
       maskMove1233)]⟩,
     ⟨(blockIndex 214), (blockIndex 320), mark214, mark320, template358, [
       (EN.Certificate.SharedKeys.v45841, maskMove637), (EN.Certificate.SharedKeys.v46134,
       maskMove1233)]⟩] (by checked_rfl)

end Representatives10592

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10624


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 214), (blockIndex 322), mark214, mark322, template358, [
      (EN.Certificate.SharedKeys.v45830, maskMove637), (EN.Certificate.SharedKeys.v46109,
      maskMove1235)]⟩,
     ⟨(blockIndex 214), (blockIndex 323), mark214, mark323, template358, [
       (EN.Certificate.SharedKeys.v45879, maskMove637), (EN.Certificate.SharedKeys.v46135,
       maskMove1233)]⟩,
     ⟨(blockIndex 214), (blockIndex 324), mark214, mark324, template358, [
       (EN.Certificate.SharedKeys.v45878, maskMove637), (EN.Certificate.SharedKeys.v46119,
       maskMove1235)]⟩,
     ⟨(blockIndex 214), (blockIndex 326), mark214, mark326, template358, [
       (EN.Certificate.SharedKeys.v45874, maskMove637), (EN.Certificate.SharedKeys.v46126,
       maskMove1235)]⟩,
     ⟨(blockIndex 214), (blockIndex 327), mark214, mark327, template359, [
       (EN.Certificate.SharedKeys.v46049, maskMove642), (EN.Certificate.SharedKeys.v46168,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 328), mark214, mark328, template359, [
       (EN.Certificate.SharedKeys.v46068, maskMove642), (EN.Certificate.SharedKeys.v46178,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 330), mark214, mark330, template359, [
       (EN.Certificate.SharedKeys.v46059, maskMove642), (EN.Certificate.SharedKeys.v46185,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 331), mark214, mark331, template359, [
       (EN.Certificate.SharedKeys.v46049, maskMove644), (EN.Certificate.SharedKeys.v46146,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 332), mark214, mark332, template359, [
       (EN.Certificate.SharedKeys.v46079, maskMove642), (EN.Certificate.SharedKeys.v46193,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 334), mark214, mark334, template359, [
       (EN.Certificate.SharedKeys.v46073, maskMove642), (EN.Certificate.SharedKeys.v46168,
       maskMove1243)]⟩,
     ⟨(blockIndex 214), (blockIndex 335), mark214, mark335, template359, [
       (EN.Certificate.SharedKeys.v46088, maskMove642), (EN.Certificate.SharedKeys.v46194,
       maskMove1241)]⟩,
     ⟨(blockIndex 214), (blockIndex 336), mark214, mark336, template359, [
       (EN.Certificate.SharedKeys.v46079, maskMove644), (EN.Certificate.SharedKeys.v46178,
       maskMove1243)]⟩,
     ⟨(blockIndex 214), (blockIndex 338), mark214, mark338, template359, [
       (EN.Certificate.SharedKeys.v46085, maskMove644), (EN.Certificate.SharedKeys.v46185,
       maskMove1243)]⟩,
     ⟨(blockIndex 234), (blockIndex 234), mark234, mark234, template363, [
       (EN.Certificate.SharedKeys.v36423, maskMove576), (EN.Certificate.SharedKeys.v45736,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 235), mark234, mark235, template363, [
       (EN.Certificate.SharedKeys.v36426, maskMove576), (EN.Certificate.SharedKeys.v45739,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 236), mark234, mark236, template363, [
       (EN.Certificate.SharedKeys.v36431, maskMove576), (EN.Certificate.SharedKeys.v45743,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 237), mark234, mark237, template363, [
       (EN.Certificate.SharedKeys.v36429, maskMove576), (EN.Certificate.SharedKeys.v45742,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 238), mark234, mark238, template363, [
       (EN.Certificate.SharedKeys.v36417, maskMove576), (EN.Certificate.SharedKeys.v45729,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 239), mark234, mark239, template363, [
       (EN.Certificate.SharedKeys.v36424, maskMove576), (EN.Certificate.SharedKeys.v45738,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 240), mark234, mark240, template363, [
       (EN.Certificate.SharedKeys.v36425, maskMove577), (EN.Certificate.SharedKeys.v45737,
       maskMove1158)]⟩,
     ⟨(blockIndex 234), (blockIndex 241), mark234, mark241, template363, [
       (EN.Certificate.SharedKeys.v36427, maskMove576), (EN.Certificate.SharedKeys.v45741,
       maskMove1157)]⟩,
     ⟨(blockIndex 234), (blockIndex 242), mark234, mark242, template363, [
       (EN.Certificate.SharedKeys.v36428, maskMove577), (EN.Certificate.SharedKeys.v45740,
       maskMove1158)]⟩,
     ⟨(blockIndex 234), (blockIndex 243), mark234, mark243, template363, [
       (EN.Certificate.SharedKeys.v36430, maskMove577), (EN.Certificate.SharedKeys.v45744,
       maskMove1158)]⟩,
     ⟨(blockIndex 234), (blockIndex 244), mark234, mark244, template364, [
       (EN.Certificate.SharedKeys.v42399, maskMove578), (EN.Certificate.SharedKeys.v46256,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 245), mark234, mark245, template364, [
       (EN.Certificate.SharedKeys.v42403, maskMove578), (EN.Certificate.SharedKeys.v46257,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 246), mark234, mark246, template364, [
       (EN.Certificate.SharedKeys.v42409, maskMove578), (EN.Certificate.SharedKeys.v46260,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 247), mark234, mark247, template364, [
       (EN.Certificate.SharedKeys.v42407, maskMove578), (EN.Certificate.SharedKeys.v46259,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 248), mark234, mark248, template364, [
       (EN.Certificate.SharedKeys.v42408, maskMove578), (EN.Certificate.SharedKeys.v46258,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 249), mark234, mark249, template364, [
       (EN.Certificate.SharedKeys.v42390, maskMove578), (EN.Certificate.SharedKeys.v46261,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 250), mark234, mark250, template364, [
       (EN.Certificate.SharedKeys.v42402, maskMove578), (EN.Certificate.SharedKeys.v46264,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 251), mark234, mark251, template364, [
       (EN.Certificate.SharedKeys.v42400, maskMove578), (EN.Certificate.SharedKeys.v46262,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 252), mark234, mark252, template364, [
       (EN.Certificate.SharedKeys.v42406, maskMove578), (EN.Certificate.SharedKeys.v46267,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives10624

namespace Representatives10656


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 234), (blockIndex 253), mark234, mark253, template364, [
      (EN.Certificate.SharedKeys.v42404, maskMove578), (EN.Certificate.SharedKeys.v46265,
      maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 254), mark234, mark254, template364, [
       (EN.Certificate.SharedKeys.v42410, maskMove578), (EN.Certificate.SharedKeys.v46269,
       maskMove1160)]⟩,
     ⟨(blockIndex 234), (blockIndex 274), mark234, mark274, template365, [
       (EN.Certificate.SharedKeys.v42236, maskMove604), (EN.Certificate.SharedKeys.v46600,
       maskMove1198)]⟩,
     ⟨(blockIndex 234), (blockIndex 275), mark234, mark275, template365, [
       (EN.Certificate.SharedKeys.v42241, maskMove604), (EN.Certificate.SharedKeys.v46601,
       maskMove1197)]⟩,
     ⟨(blockIndex 234), (blockIndex 276), mark234, mark276, template365, [
       (EN.Certificate.SharedKeys.v42241, maskMove605), (EN.Certificate.SharedKeys.v46601,
       maskMove1198)]⟩,
     ⟨(blockIndex 234), (blockIndex 277), mark234, mark277, template365, [
       (EN.Certificate.SharedKeys.v42238, maskMove604), (EN.Certificate.SharedKeys.v46602,
       maskMove1198)]⟩,
     ⟨(blockIndex 234), (blockIndex 278), mark234, mark278, template365, [
       (EN.Certificate.SharedKeys.v42225, maskMove604), (EN.Certificate.SharedKeys.v46607,
       maskMove1197)]⟩,
     ⟨(blockIndex 234), (blockIndex 279), mark234, mark279, template365, [
       (EN.Certificate.SharedKeys.v42225, maskMove605), (EN.Certificate.SharedKeys.v46607,
       maskMove1198)]⟩,
     ⟨(blockIndex 234), (blockIndex 280), mark234, mark280, template365, [
       (EN.Certificate.SharedKeys.v42237, maskMove604), (EN.Certificate.SharedKeys.v46604,
       maskMove1197)]⟩,
     ⟨(blockIndex 234), (blockIndex 281), mark234, mark281, template365, [
       (EN.Certificate.SharedKeys.v42240, maskMove604), (EN.Certificate.SharedKeys.v46608,
       maskMove1198)]⟩,
     ⟨(blockIndex 234), (blockIndex 282), mark234, mark282, template365, [
       (EN.Certificate.SharedKeys.v42242, maskMove605), (EN.Certificate.SharedKeys.v46605,
       maskMove1197)]⟩,
     ⟨(blockIndex 234), (blockIndex 283), mark234, mark283, template365, [
       (EN.Certificate.SharedKeys.v42239, maskMove604), (EN.Certificate.SharedKeys.v46606,
       maskMove1197)]⟩,
     ⟨(blockIndex 234), (blockIndex 284), mark234, mark284, template366, [
       (EN.Certificate.SharedKeys.v46465, maskMove607), (EN.Certificate.SharedKeys.v46675,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 285), mark234, mark285, template366, [
       (EN.Certificate.SharedKeys.v46466, maskMove606), (EN.Certificate.SharedKeys.v46676,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 286), mark234, mark286, template366, [
       (EN.Certificate.SharedKeys.v46467, maskMove606), (EN.Certificate.SharedKeys.v46677,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 287), mark234, mark287, template366, [
       (EN.Certificate.SharedKeys.v46468, maskMove606), (EN.Certificate.SharedKeys.v46678,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 288), mark234, mark288, template366, [
       (EN.Certificate.SharedKeys.v46452, maskMove606), (EN.Certificate.SharedKeys.v46661,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 289), mark234, mark289, template366, [
       (EN.Certificate.SharedKeys.v46452, maskMove607), (EN.Certificate.SharedKeys.v46686,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 290), mark234, mark290, template366, [
       (EN.Certificate.SharedKeys.v46467, maskMove607), (EN.Certificate.SharedKeys.v46687,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 291), mark234, mark291, template366, [
       (EN.Certificate.SharedKeys.v46466, maskMove607), (EN.Certificate.SharedKeys.v46680,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 292), mark234, mark292, template366, [
       (EN.Certificate.SharedKeys.v46469, maskMove607), (EN.Certificate.SharedKeys.v46688,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 293), mark234, mark293, template366, [
       (EN.Certificate.SharedKeys.v46469, maskMove606), (EN.Certificate.SharedKeys.v46681,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 294), mark234, mark294, template366, [
       (EN.Certificate.SharedKeys.v46470, maskMove606), (EN.Certificate.SharedKeys.v46682,
       maskMove1199)]⟩,
     ⟨(blockIndex 234), (blockIndex 295), mark234, mark295, template367, [
       (EN.Certificate.SharedKeys.v42268, maskMove645), (EN.Certificate.SharedKeys.v46609,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 297), mark234, mark297, template367, [
       (EN.Certificate.SharedKeys.v42270, maskMove645), (EN.Certificate.SharedKeys.v46610,
       maskMove1246)]⟩,
     ⟨(blockIndex 234), (blockIndex 298), mark234, mark298, template367, [
       (EN.Certificate.SharedKeys.v42256, maskMove645), (EN.Certificate.SharedKeys.v46611,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 299), mark234, mark299, template367, [
       (EN.Certificate.SharedKeys.v42232, maskMove645), (EN.Certificate.SharedKeys.v46619,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 300), mark234, mark300, template367, [
       (EN.Certificate.SharedKeys.v42266, maskMove645), (EN.Certificate.SharedKeys.v46621,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 301), mark234, mark301, template367, [
       (EN.Certificate.SharedKeys.v42234, maskMove646), (EN.Certificate.SharedKeys.v46620,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 302), mark234, mark302, template367, [
       (EN.Certificate.SharedKeys.v42249, maskMove645), (EN.Certificate.SharedKeys.v46613,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 303), mark234, mark303, template367, [
       (EN.Certificate.SharedKeys.v42271, maskMove645), (EN.Certificate.SharedKeys.v46614,
       maskMove1245)]⟩,
     ⟨(blockIndex 234), (blockIndex 304), mark234, mark304, template367, [
       (EN.Certificate.SharedKeys.v42261, maskMove645), (EN.Certificate.SharedKeys.v46615,
       maskMove1245)]⟩] (by checked_rfl)

end Representatives10656

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10688


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 234), (blockIndex 305), mark234, mark305, template368, [
      (EN.Certificate.SharedKeys.v46472, maskMove647), (EN.Certificate.SharedKeys.v46689,
      maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 306), mark234, mark306, template368, [
       (EN.Certificate.SharedKeys.v46466, maskMove647), (EN.Certificate.SharedKeys.v46676,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 307), mark234, mark307, template368, [
       (EN.Certificate.SharedKeys.v46473, maskMove647), (EN.Certificate.SharedKeys.v46690,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 308), mark234, mark308, template368, [
       (EN.Certificate.SharedKeys.v46474, maskMove647), (EN.Certificate.SharedKeys.v46691,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 309), mark234, mark309, template368, [
       (EN.Certificate.SharedKeys.v46453, maskMove647), (EN.Certificate.SharedKeys.v46662,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 310), mark234, mark310, template368, [
       (EN.Certificate.SharedKeys.v46456, maskMove648), (EN.Certificate.SharedKeys.v46699,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 311), mark234, mark311, template368, [
       (EN.Certificate.SharedKeys.v46482, maskMove647), (EN.Certificate.SharedKeys.v46701,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 312), mark234, mark312, template368, [
       (EN.Certificate.SharedKeys.v46481, maskMove647), (EN.Certificate.SharedKeys.v46700,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 313), mark234, mark313, template368, [
       (EN.Certificate.SharedKeys.v46475, maskMove648), (EN.Certificate.SharedKeys.v46693,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 314), mark234, mark314, template368, [
       (EN.Certificate.SharedKeys.v46476, maskMove647), (EN.Certificate.SharedKeys.v46694,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 315), mark234, mark315, template368, [
       (EN.Certificate.SharedKeys.v46477, maskMove647), (EN.Certificate.SharedKeys.v46695,
       maskMove1247)]⟩,
     ⟨(blockIndex 234), (blockIndex 316), mark234, mark316, template369, [
       (EN.Certificate.SharedKeys.v43103, maskMove651), (EN.Certificate.SharedKeys.v46926,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 317), mark234, mark317, template369, [
       (EN.Certificate.SharedKeys.v43106, maskMove651), (EN.Certificate.SharedKeys.v46927,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 318), mark234, mark318, template369, [
       (EN.Certificate.SharedKeys.v43112, maskMove651), (EN.Certificate.SharedKeys.v46928,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 319), mark234, mark319, template369, [
       (EN.Certificate.SharedKeys.v43109, maskMove651), (EN.Certificate.SharedKeys.v46929,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 320), mark234, mark320, template369, [
       (EN.Certificate.SharedKeys.v43089, maskMove651), (EN.Certificate.SharedKeys.v46933,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 321), mark234, mark321, template369, [
       (EN.Certificate.SharedKeys.v43095, maskMove651), (EN.Certificate.SharedKeys.v46934,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 322), mark234, mark322, template369, [
       (EN.Certificate.SharedKeys.v43104, maskMove651), (EN.Certificate.SharedKeys.v46899,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 323), mark234, mark323, template369, [
       (EN.Certificate.SharedKeys.v43098, maskMove652), (EN.Certificate.SharedKeys.v46935,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 324), mark234, mark324, template369, [
       (EN.Certificate.SharedKeys.v43107, maskMove651), (EN.Certificate.SharedKeys.v46900,
       maskMove1251)]⟩,
     ⟨(blockIndex 234), (blockIndex 325), mark234, mark325, template369, [
       (EN.Certificate.SharedKeys.v43113, maskMove651), (EN.Certificate.SharedKeys.v46911,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 326), mark234, mark326, template369, [
       (EN.Certificate.SharedKeys.v43110, maskMove651), (EN.Certificate.SharedKeys.v46919,
       maskMove1250)]⟩,
     ⟨(blockIndex 234), (blockIndex 327), mark234, mark327, template370, [
       (EN.Certificate.SharedKeys.v46864, maskMove659), (EN.Certificate.SharedKeys.v47014,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 328), mark234, mark328, template370, [
       (EN.Certificate.SharedKeys.v46865, maskMove657), (EN.Certificate.SharedKeys.v47015,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 329), mark234, mark329, template370, [
       (EN.Certificate.SharedKeys.v46866, maskMove657), (EN.Certificate.SharedKeys.v47016,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 330), mark234, mark330, template370, [
       (EN.Certificate.SharedKeys.v46867, maskMove657), (EN.Certificate.SharedKeys.v47017,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 331), mark234, mark331, template370, [
       (EN.Certificate.SharedKeys.v46857, maskMove657), (EN.Certificate.SharedKeys.v46965,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 332), mark234, mark332, template370, [
       (EN.Certificate.SharedKeys.v46857, maskMove659), (EN.Certificate.SharedKeys.v47021,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 333), mark234, mark333, template370, [
       (EN.Certificate.SharedKeys.v46866, maskMove659), (EN.Certificate.SharedKeys.v47022,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 334), mark234, mark334, template370, [
       (EN.Certificate.SharedKeys.v46865, maskMove659), (EN.Certificate.SharedKeys.v46987,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 335), mark234, mark335, template370, [
       (EN.Certificate.SharedKeys.v46869, maskMove659), (EN.Certificate.SharedKeys.v47023,
       maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 336), mark234, mark336, template370, [
       (EN.Certificate.SharedKeys.v46868, maskMove659), (EN.Certificate.SharedKeys.v46988,
       maskMove1257)]⟩] (by checked_rfl)

end Representatives10688

namespace Representatives10720


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 234), (blockIndex 337), mark234, mark337, template370, [
      (EN.Certificate.SharedKeys.v46869, maskMove657), (EN.Certificate.SharedKeys.v46999,
      maskMove1256)]⟩,
     ⟨(blockIndex 234), (blockIndex 338), mark234, mark338, template370, [
       (EN.Certificate.SharedKeys.v46870, maskMove657), (EN.Certificate.SharedKeys.v47007,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 236), mark236, mark236, template363, [
       (EN.Certificate.SharedKeys.v36453, maskMove576), (EN.Certificate.SharedKeys.v45767,
       maskMove1157)]⟩,
     ⟨(blockIndex 236), (blockIndex 237), mark236, mark237, template363, [
       (EN.Certificate.SharedKeys.v36449, maskMove576), (EN.Certificate.SharedKeys.v45764,
       maskMove1157)]⟩,
     ⟨(blockIndex 236), (blockIndex 238), mark236, mark238, template363, [
       (EN.Certificate.SharedKeys.v36422, maskMove576), (EN.Certificate.SharedKeys.v45733,
       maskMove1157)]⟩,
     ⟨(blockIndex 236), (blockIndex 239), mark236, mark239, template363, [
       (EN.Certificate.SharedKeys.v36438, maskMove576), (EN.Certificate.SharedKeys.v45760,
       maskMove1157)]⟩,
     ⟨(blockIndex 236), (blockIndex 240), mark236, mark240, template363, [
       (EN.Certificate.SharedKeys.v36446, maskMove577), (EN.Certificate.SharedKeys.v45753,
       maskMove1158)]⟩,
     ⟨(blockIndex 236), (blockIndex 243), mark236, mark243, template363, [
       (EN.Certificate.SharedKeys.v36452, maskMove577), (EN.Certificate.SharedKeys.v45768,
       maskMove1158)]⟩,
     ⟨(blockIndex 236), (blockIndex 244), mark236, mark244, template364, [
       (EN.Certificate.SharedKeys.v42409, maskMove578), (EN.Certificate.SharedKeys.v46260,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 246), mark236, mark246, template364, [
       (EN.Certificate.SharedKeys.v42448, maskMove578), (EN.Certificate.SharedKeys.v46290,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 247), mark236, mark247, template364, [
       (EN.Certificate.SharedKeys.v42441, maskMove578), (EN.Certificate.SharedKeys.v46282,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 248), mark236, mark248, template364, [
       (EN.Certificate.SharedKeys.v42445, maskMove578), (EN.Certificate.SharedKeys.v46273,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 249), mark236, mark249, template364, [
       (EN.Certificate.SharedKeys.v42396, maskMove578), (EN.Certificate.SharedKeys.v46291,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 250), mark236, mark250, template364, [
       (EN.Certificate.SharedKeys.v42436, maskMove578), (EN.Certificate.SharedKeys.v46294,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 251), mark236, mark251, template364, [
       (EN.Certificate.SharedKeys.v42420, maskMove578), (EN.Certificate.SharedKeys.v46292,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 254), mark236, mark254, template364, [
       (EN.Certificate.SharedKeys.v42449, maskMove578), (EN.Certificate.SharedKeys.v46296,
       maskMove1160)]⟩,
     ⟨(blockIndex 236), (blockIndex 275), mark236, mark275, template365, [
       (EN.Certificate.SharedKeys.v42270, maskMove604), (EN.Certificate.SharedKeys.v46610,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 277), mark236, mark277, template365, [
       (EN.Certificate.SharedKeys.v42256, maskMove605), (EN.Certificate.SharedKeys.v46611,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 278), mark236, mark278, template365, [
       (EN.Certificate.SharedKeys.v42234, maskMove604), (EN.Certificate.SharedKeys.v46620,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 279), mark236, mark279, template365, [
       (EN.Certificate.SharedKeys.v42232, maskMove605), (EN.Certificate.SharedKeys.v46619,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 280), mark236, mark280, template365, [
       (EN.Certificate.SharedKeys.v42251, maskMove604), (EN.Certificate.SharedKeys.v46616,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 281), mark236, mark281, template365, [
       (EN.Certificate.SharedKeys.v42266, maskMove605), (EN.Certificate.SharedKeys.v46621,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 282), mark236, mark282, template365, [
       (EN.Certificate.SharedKeys.v42269, maskMove605), (EN.Certificate.SharedKeys.v46617,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 283), mark236, mark283, template365, [
       (EN.Certificate.SharedKeys.v42263, maskMove604), (EN.Certificate.SharedKeys.v46618,
       maskMove1198)]⟩,
     ⟨(blockIndex 236), (blockIndex 284), mark236, mark284, template366, [
       (EN.Certificate.SharedKeys.v46467, maskMove606), (EN.Certificate.SharedKeys.v46677,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 285), mark236, mark285, template366, [
       (EN.Certificate.SharedKeys.v46473, maskMove606), (EN.Certificate.SharedKeys.v46690,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 286), mark236, mark286, template366, [
       (EN.Certificate.SharedKeys.v46483, maskMove606), (EN.Certificate.SharedKeys.v46702,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 287), mark236, mark287, template366, [
       (EN.Certificate.SharedKeys.v46484, maskMove606), (EN.Certificate.SharedKeys.v46703,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 288), mark236, mark288, template366, [
       (EN.Certificate.SharedKeys.v46454, maskMove606), (EN.Certificate.SharedKeys.v46663,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 289), mark236, mark289, template366, [
       (EN.Certificate.SharedKeys.v46463, maskMove607), (EN.Certificate.SharedKeys.v46711,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 290), mark236, mark290, template366, [
       (EN.Certificate.SharedKeys.v46490, maskMove607), (EN.Certificate.SharedKeys.v46712,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 291), mark236, mark291, template366, [
       (EN.Certificate.SharedKeys.v46481, maskMove607), (EN.Certificate.SharedKeys.v46705,
       maskMove1199)]⟩] (by checked_rfl)

end Representatives10720

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10752


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 236), (blockIndex 292), mark236, mark292, template366, [
      (EN.Certificate.SharedKeys.v46491, maskMove606), (EN.Certificate.SharedKeys.v46713,
      maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 293), mark236, mark293, template366, [
       (EN.Certificate.SharedKeys.v46485, maskMove606), (EN.Certificate.SharedKeys.v46706,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 294), mark236, mark294, template366, [
       (EN.Certificate.SharedKeys.v46486, maskMove606), (EN.Certificate.SharedKeys.v46707,
       maskMove1199)]⟩,
     ⟨(blockIndex 236), (blockIndex 316), mark236, mark316, template369, [
       (EN.Certificate.SharedKeys.v43112, maskMove651), (EN.Certificate.SharedKeys.v46928,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 318), mark236, mark318, template369, [
       (EN.Certificate.SharedKeys.v43126, maskMove651), (EN.Certificate.SharedKeys.v46936,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 319), mark236, mark319, template369, [
       (EN.Certificate.SharedKeys.v43122, maskMove651), (EN.Certificate.SharedKeys.v46937,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 320), mark236, mark320, template369, [
       (EN.Certificate.SharedKeys.v43093, maskMove651), (EN.Certificate.SharedKeys.v46940,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 321), mark236, mark321, template369, [
       (EN.Certificate.SharedKeys.v43102, maskMove651), (EN.Certificate.SharedKeys.v46941,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 322), mark236, mark322, template369, [
       (EN.Certificate.SharedKeys.v43113, maskMove653), (EN.Certificate.SharedKeys.v46901,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 325), mark236, mark325, template369, [
       (EN.Certificate.SharedKeys.v43127, maskMove651), (EN.Certificate.SharedKeys.v46912,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 326), mark236, mark326, template369, [
       (EN.Certificate.SharedKeys.v43123, maskMove653), (EN.Certificate.SharedKeys.v46920,
       maskMove1250)]⟩,
     ⟨(blockIndex 236), (blockIndex 327), mark236, mark327, template370, [
       (EN.Certificate.SharedKeys.v46866, maskMove657), (EN.Certificate.SharedKeys.v47016,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 329), mark236, mark329, template370, [
       (EN.Certificate.SharedKeys.v46872, maskMove657), (EN.Certificate.SharedKeys.v47024,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 330), mark236, mark330, template370, [
       (EN.Certificate.SharedKeys.v46873, maskMove657), (EN.Certificate.SharedKeys.v47025,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 331), mark236, mark331, template370, [
       (EN.Certificate.SharedKeys.v46858, maskMove657), (EN.Certificate.SharedKeys.v46966,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 332), mark236, mark332, template370, [
       (EN.Certificate.SharedKeys.v46863, maskMove659), (EN.Certificate.SharedKeys.v47028,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 333), mark236, mark333, template370, [
       (EN.Certificate.SharedKeys.v46878, maskMove659), (EN.Certificate.SharedKeys.v47029,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 334), mark236, mark334, template370, [
       (EN.Certificate.SharedKeys.v46869, maskMove658), (EN.Certificate.SharedKeys.v46989,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 337), mark236, mark337, template370, [
       (EN.Certificate.SharedKeys.v46874, maskMove657), (EN.Certificate.SharedKeys.v47000,
       maskMove1256)]⟩,
     ⟨(blockIndex 236), (blockIndex 338), mark236, mark338, template370, [
       (EN.Certificate.SharedKeys.v46875, maskMove657), (EN.Certificate.SharedKeys.v47008,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 237), mark237, mark237, template363, [
       (EN.Certificate.SharedKeys.v36447, maskMove576), (EN.Certificate.SharedKeys.v45763,
       maskMove1157)]⟩,
     ⟨(blockIndex 237), (blockIndex 238), mark237, mark238, template363, [
       (EN.Certificate.SharedKeys.v36420, maskMove576), (EN.Certificate.SharedKeys.v45732,
       maskMove1157)]⟩,
     ⟨(blockIndex 237), (blockIndex 239), mark237, mark239, template363, [
       (EN.Certificate.SharedKeys.v36436, maskMove576), (EN.Certificate.SharedKeys.v45759,
       maskMove1157)]⟩,
     ⟨(blockIndex 237), (blockIndex 240), mark237, mark240, template363, [
       (EN.Certificate.SharedKeys.v36443, maskMove577), (EN.Certificate.SharedKeys.v45752,
       maskMove1158)]⟩,
     ⟨(blockIndex 237), (blockIndex 243), mark237, mark243, template363, [
       (EN.Certificate.SharedKeys.v36448, maskMove577), (EN.Certificate.SharedKeys.v45765,
       maskMove1158)]⟩,
     ⟨(blockIndex 237), (blockIndex 244), mark237, mark244, template364, [
       (EN.Certificate.SharedKeys.v42407, maskMove578), (EN.Certificate.SharedKeys.v46259,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 246), mark237, mark246, template364, [
       (EN.Certificate.SharedKeys.v42441, maskMove578), (EN.Certificate.SharedKeys.v46282,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 247), mark237, mark247, template364, [
       (EN.Certificate.SharedKeys.v42439, maskMove578), (EN.Certificate.SharedKeys.v46281,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 248), mark237, mark248, template364, [
       (EN.Certificate.SharedKeys.v42440, maskMove578), (EN.Certificate.SharedKeys.v46272,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 249), mark237, mark249, template364, [
       (EN.Certificate.SharedKeys.v42394, maskMove578), (EN.Certificate.SharedKeys.v46283,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 250), mark237, mark250, template364, [
       (EN.Certificate.SharedKeys.v42434, maskMove578), (EN.Certificate.SharedKeys.v46286,
       maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 251), mark237, mark251, template364, [
       (EN.Certificate.SharedKeys.v42418, maskMove578), (EN.Certificate.SharedKeys.v46284,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives10752

namespace Representatives10784


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 237), (blockIndex 254), mark237, mark254, template364, [
      (EN.Certificate.SharedKeys.v42442, maskMove578), (EN.Certificate.SharedKeys.v46288,
      maskMove1160)]⟩,
     ⟨(blockIndex 237), (blockIndex 277), mark237, mark277, template365, [
       (EN.Certificate.SharedKeys.v42253, maskMove604), (EN.Certificate.SharedKeys.v46622,
       maskMove1198)]⟩,
     ⟨(blockIndex 237), (blockIndex 278), mark237, mark278, template365, [
       (EN.Certificate.SharedKeys.v42228, maskMove604), (EN.Certificate.SharedKeys.v46627,
       maskMove1197)]⟩,
     ⟨(blockIndex 237), (blockIndex 279), mark237, mark279, template365, [
       (EN.Certificate.SharedKeys.v42228, maskMove605), (EN.Certificate.SharedKeys.v46627,
       maskMove1198)]⟩,
     ⟨(blockIndex 237), (blockIndex 280), mark237, mark280, template365, [
       (EN.Certificate.SharedKeys.v42245, maskMove604), (EN.Certificate.SharedKeys.v46624,
       maskMove1197)]⟩,
     ⟨(blockIndex 237), (blockIndex 281), mark237, mark281, template365, [
       (EN.Certificate.SharedKeys.v42255, maskMove604), (EN.Certificate.SharedKeys.v46628,
       maskMove1198)]⟩,
     ⟨(blockIndex 237), (blockIndex 282), mark237, mark282, template365, [
       (EN.Certificate.SharedKeys.v42257, maskMove605), (EN.Certificate.SharedKeys.v46625,
       maskMove1197)]⟩,
     ⟨(blockIndex 237), (blockIndex 283), mark237, mark283, template365, [
       (EN.Certificate.SharedKeys.v42254, maskMove604), (EN.Certificate.SharedKeys.v46626,
       maskMove1197)]⟩,
     ⟨(blockIndex 237), (blockIndex 284), mark237, mark284, template366, [
       (EN.Certificate.SharedKeys.v46468, maskMove606), (EN.Certificate.SharedKeys.v46678,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 285), mark237, mark285, template366, [
       (EN.Certificate.SharedKeys.v46474, maskMove606), (EN.Certificate.SharedKeys.v46691,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 286), mark237, mark286, template366, [
       (EN.Certificate.SharedKeys.v46484, maskMove606), (EN.Certificate.SharedKeys.v46703,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 287), mark237, mark287, template366, [
       (EN.Certificate.SharedKeys.v46492, maskMove606), (EN.Certificate.SharedKeys.v46714,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 288), mark237, mark288, template366, [
       (EN.Certificate.SharedKeys.v46455, maskMove606), (EN.Certificate.SharedKeys.v46664,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 289), mark237, mark289, template366, [
       (EN.Certificate.SharedKeys.v46459, maskMove607), (EN.Certificate.SharedKeys.v46722,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 290), mark237, mark290, template366, [
       (EN.Certificate.SharedKeys.v46487, maskMove607), (EN.Certificate.SharedKeys.v46723,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 291), mark237, mark291, template366, [
       (EN.Certificate.SharedKeys.v46478, maskMove607), (EN.Certificate.SharedKeys.v46716,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 292), mark237, mark292, template366, [
       (EN.Certificate.SharedKeys.v46498, maskMove606), (EN.Certificate.SharedKeys.v46724,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 293), mark237, mark293, template366, [
       (EN.Certificate.SharedKeys.v46493, maskMove606), (EN.Certificate.SharedKeys.v46717,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 294), mark237, mark294, template366, [
       (EN.Certificate.SharedKeys.v46494, maskMove606), (EN.Certificate.SharedKeys.v46718,
       maskMove1199)]⟩,
     ⟨(blockIndex 237), (blockIndex 316), mark237, mark316, template369, [
       (EN.Certificate.SharedKeys.v43109, maskMove651), (EN.Certificate.SharedKeys.v46929,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 318), mark237, mark318, template369, [
       (EN.Certificate.SharedKeys.v43122, maskMove651), (EN.Certificate.SharedKeys.v46937,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 319), mark237, mark319, template369, [
       (EN.Certificate.SharedKeys.v43119, maskMove651), (EN.Certificate.SharedKeys.v46942,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 320), mark237, mark320, template369, [
       (EN.Certificate.SharedKeys.v43091, maskMove651), (EN.Certificate.SharedKeys.v46945,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 321), mark237, mark321, template369, [
       (EN.Certificate.SharedKeys.v43100, maskMove651), (EN.Certificate.SharedKeys.v46946,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 322), mark237, mark322, template369, [
       (EN.Certificate.SharedKeys.v43110, maskMove653), (EN.Certificate.SharedKeys.v46902,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 325), mark237, mark325, template369, [
       (EN.Certificate.SharedKeys.v43123, maskMove651), (EN.Certificate.SharedKeys.v46913,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 326), mark237, mark326, template369, [
       (EN.Certificate.SharedKeys.v43120, maskMove651), (EN.Certificate.SharedKeys.v46921,
       maskMove1250)]⟩,
     ⟨(blockIndex 237), (blockIndex 327), mark237, mark327, template370, [
       (EN.Certificate.SharedKeys.v46867, maskMove657), (EN.Certificate.SharedKeys.v47017,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 329), mark237, mark329, template370, [
       (EN.Certificate.SharedKeys.v46873, maskMove657), (EN.Certificate.SharedKeys.v47025,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 330), mark237, mark330, template370, [
       (EN.Certificate.SharedKeys.v46879, maskMove657), (EN.Certificate.SharedKeys.v47030,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 331), mark237, mark331, template370, [
       (EN.Certificate.SharedKeys.v46859, maskMove657), (EN.Certificate.SharedKeys.v46967,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 332), mark237, mark332, template370, [
       (EN.Certificate.SharedKeys.v46860, maskMove659), (EN.Certificate.SharedKeys.v47033,
       maskMove1256)]⟩] (by checked_rfl)

end Representatives10784

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10816


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 237), (blockIndex 333), mark237, mark333, template370, [
      (EN.Certificate.SharedKeys.v46876, maskMove659), (EN.Certificate.SharedKeys.v47034,
      maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 334), mark237, mark334, template370, [
       (EN.Certificate.SharedKeys.v46870, maskMove658), (EN.Certificate.SharedKeys.v46990,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 337), mark237, mark337, template370, [
       (EN.Certificate.SharedKeys.v46875, maskMove658), (EN.Certificate.SharedKeys.v47001,
       maskMove1256)]⟩,
     ⟨(blockIndex 237), (blockIndex 338), mark237, mark338, template370, [
       (EN.Certificate.SharedKeys.v46880, maskMove657), (EN.Certificate.SharedKeys.v47009,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 238), mark238, mark238, template363, [
       (EN.Certificate.SharedKeys.v36416, maskMove576), (EN.Certificate.SharedKeys.v45728,
       maskMove1157)]⟩,
     ⟨(blockIndex 238), (blockIndex 239), mark238, mark239, template363, [
       (EN.Certificate.SharedKeys.v36418, maskMove576), (EN.Certificate.SharedKeys.v45731,
       maskMove1157)]⟩,
     ⟨(blockIndex 238), (blockIndex 240), mark238, mark240, template363, [
       (EN.Certificate.SharedKeys.v36419, maskMove577), (EN.Certificate.SharedKeys.v45730,
       maskMove1158)]⟩,
     ⟨(blockIndex 238), (blockIndex 243), mark238, mark243, template363, [
       (EN.Certificate.SharedKeys.v36421, maskMove577), (EN.Certificate.SharedKeys.v45734,
       maskMove1158)]⟩,
     ⟨(blockIndex 238), (blockIndex 244), mark238, mark244, template364, [
       (EN.Certificate.SharedKeys.v42390, maskMove578), (EN.Certificate.SharedKeys.v46261,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 246), mark238, mark246, template364, [
       (EN.Certificate.SharedKeys.v42396, maskMove578), (EN.Certificate.SharedKeys.v46291,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 247), mark238, mark247, template364, [
       (EN.Certificate.SharedKeys.v42394, maskMove578), (EN.Certificate.SharedKeys.v46283,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 248), mark238, mark248, template364, [
       (EN.Certificate.SharedKeys.v42395, maskMove578), (EN.Certificate.SharedKeys.v46274,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 249), mark238, mark249, template364, [
       (EN.Certificate.SharedKeys.v42389, maskMove578), (EN.Certificate.SharedKeys.v46298,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 250), mark238, mark250, template364, [
       (EN.Certificate.SharedKeys.v42393, maskMove578), (EN.Certificate.SharedKeys.v46301,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 251), mark238, mark251, template364, [
       (EN.Certificate.SharedKeys.v42391, maskMove578), (EN.Certificate.SharedKeys.v46299,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 254), mark238, mark254, template364, [
       (EN.Certificate.SharedKeys.v42397, maskMove578), (EN.Certificate.SharedKeys.v46303,
       maskMove1160)]⟩,
     ⟨(blockIndex 238), (blockIndex 278), mark238, mark278, template365, [
       (EN.Certificate.SharedKeys.v42223, maskMove604), (EN.Certificate.SharedKeys.v46656,
       maskMove1197)]⟩,
     ⟨(blockIndex 238), (blockIndex 279), mark238, mark279, template365, [
       (EN.Certificate.SharedKeys.v42224, maskMove604), (EN.Certificate.SharedKeys.v46657,
       maskMove1198)]⟩,
     ⟨(blockIndex 238), (blockIndex 280), mark238, mark280, template365, [
       (EN.Certificate.SharedKeys.v42226, maskMove604), (EN.Certificate.SharedKeys.v46641,
       maskMove1197)]⟩,
     ⟨(blockIndex 238), (blockIndex 281), mark238, mark281, template365, [
       (EN.Certificate.SharedKeys.v42231, maskMove604), (EN.Certificate.SharedKeys.v46658,
       maskMove1197)]⟩,
     ⟨(blockIndex 238), (blockIndex 282), mark238, mark282, template365, [
       (EN.Certificate.SharedKeys.v42235, maskMove604), (EN.Certificate.SharedKeys.v46648,
       maskMove1197)]⟩,
     ⟨(blockIndex 238), (blockIndex 283), mark238, mark283, template365, [
       (EN.Certificate.SharedKeys.v42229, maskMove604), (EN.Certificate.SharedKeys.v46653,
       maskMove1197)]⟩,
     ⟨(blockIndex 238), (blockIndex 284), mark238, mark284, template366, [
       (EN.Certificate.SharedKeys.v46452, maskMove607), (EN.Certificate.SharedKeys.v46686,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 285), mark238, mark285, template366, [
       (EN.Certificate.SharedKeys.v46456, maskMove607), (EN.Certificate.SharedKeys.v46699,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 286), mark238, mark286, template366, [
       (EN.Certificate.SharedKeys.v46463, maskMove607), (EN.Certificate.SharedKeys.v46711,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 287), mark238, mark287, template366, [
       (EN.Certificate.SharedKeys.v46459, maskMove607), (EN.Certificate.SharedKeys.v46722,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 288), mark238, mark288, template366, [
       (EN.Certificate.SharedKeys.v46462, maskMove607), (EN.Certificate.SharedKeys.v46672,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 289), mark238, mark289, template366, [
       (EN.Certificate.SharedKeys.v46451, maskMove607), (EN.Certificate.SharedKeys.v46774,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 290), mark238, mark290, template366, [
       (EN.Certificate.SharedKeys.v46454, maskMove607), (EN.Certificate.SharedKeys.v46775,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 291), mark238, mark291, template366, [
       (EN.Certificate.SharedKeys.v46453, maskMove607), (EN.Certificate.SharedKeys.v46741,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 292), mark238, mark292, template366, [
       (EN.Certificate.SharedKeys.v46457, maskMove607), (EN.Certificate.SharedKeys.v46776,
       maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 293), mark238, mark293, template366, [
       (EN.Certificate.SharedKeys.v46464, maskMove607), (EN.Certificate.SharedKeys.v46749,
       maskMove1199)]⟩] (by checked_rfl)

end Representatives10816

namespace Representatives10848


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 238), (blockIndex 294), mark238, mark294, template366, [
      (EN.Certificate.SharedKeys.v46460, maskMove607), (EN.Certificate.SharedKeys.v46756,
      maskMove1199)]⟩,
     ⟨(blockIndex 238), (blockIndex 316), mark238, mark316, template369, [
       (EN.Certificate.SharedKeys.v43089, maskMove651), (EN.Certificate.SharedKeys.v46933,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 318), mark238, mark318, template369, [
       (EN.Certificate.SharedKeys.v43093, maskMove651), (EN.Certificate.SharedKeys.v46940,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 319), mark238, mark319, template369, [
       (EN.Certificate.SharedKeys.v43091, maskMove651), (EN.Certificate.SharedKeys.v46945,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 320), mark238, mark320, template369, [
       (EN.Certificate.SharedKeys.v43087, maskMove651), (EN.Certificate.SharedKeys.v46956,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 321), mark238, mark321, template369, [
       (EN.Certificate.SharedKeys.v43088, maskMove651), (EN.Certificate.SharedKeys.v46957,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 322), mark238, mark322, template369, [
       (EN.Certificate.SharedKeys.v43089, maskMove653), (EN.Certificate.SharedKeys.v46906,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 325), mark238, mark325, template369, [
       (EN.Certificate.SharedKeys.v43093, maskMove653), (EN.Certificate.SharedKeys.v46916,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 326), mark238, mark326, template369, [
       (EN.Certificate.SharedKeys.v43091, maskMove653), (EN.Certificate.SharedKeys.v46924,
       maskMove1250)]⟩,
     ⟨(blockIndex 238), (blockIndex 327), mark238, mark327, template370, [
       (EN.Certificate.SharedKeys.v46857, maskMove659), (EN.Certificate.SharedKeys.v47021,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 329), mark238, mark329, template370, [
       (EN.Certificate.SharedKeys.v46863, maskMove659), (EN.Certificate.SharedKeys.v47028,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 330), mark238, mark330, template370, [
       (EN.Certificate.SharedKeys.v46860, maskMove659), (EN.Certificate.SharedKeys.v47033,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 331), mark238, mark331, template370, [
       (EN.Certificate.SharedKeys.v46862, maskMove659), (EN.Certificate.SharedKeys.v46970,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 332), mark238, mark332, template370, [
       (EN.Certificate.SharedKeys.v46856, maskMove659), (EN.Certificate.SharedKeys.v47044,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 333), mark238, mark333, template370, [
       (EN.Certificate.SharedKeys.v46858, maskMove659), (EN.Certificate.SharedKeys.v47045,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 334), mark238, mark334, template370, [
       (EN.Certificate.SharedKeys.v46857, maskMove661), (EN.Certificate.SharedKeys.v46994,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 337), mark238, mark337, template370, [
       (EN.Certificate.SharedKeys.v46863, maskMove661), (EN.Certificate.SharedKeys.v47004,
       maskMove1256)]⟩,
     ⟨(blockIndex 238), (blockIndex 338), mark238, mark338, template370, [
       (EN.Certificate.SharedKeys.v46860, maskMove661), (EN.Certificate.SharedKeys.v47012,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 239), mark239, mark239, template363, [
       (EN.Certificate.SharedKeys.v36432, maskMove576), (EN.Certificate.SharedKeys.v45757,
       maskMove1157)]⟩,
     ⟨(blockIndex 239), (blockIndex 240), mark239, mark240, template363, [
       (EN.Certificate.SharedKeys.v36433, maskMove577), (EN.Certificate.SharedKeys.v45748,
       maskMove1158)]⟩,
     ⟨(blockIndex 239), (blockIndex 241), mark239, mark241, template363, [
       (EN.Certificate.SharedKeys.v36434, maskMove576), (EN.Certificate.SharedKeys.v45758,
       maskMove1157)]⟩,
     ⟨(blockIndex 239), (blockIndex 242), mark239, mark242, template363, [
       (EN.Certificate.SharedKeys.v36435, maskMove577), (EN.Certificate.SharedKeys.v45751,
       maskMove1159)]⟩,
     ⟨(blockIndex 239), (blockIndex 243), mark239, mark243, template363, [
       (EN.Certificate.SharedKeys.v36437, maskMove577), (EN.Certificate.SharedKeys.v45761,
       maskMove1158)]⟩,
     ⟨(blockIndex 239), (blockIndex 244), mark239, mark244, template364, [
       (EN.Certificate.SharedKeys.v42402, maskMove578), (EN.Certificate.SharedKeys.v46264,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 245), mark239, mark245, template364, [
       (EN.Certificate.SharedKeys.v42406, maskMove579), (EN.Certificate.SharedKeys.v46267,
       maskMove1161)]⟩,
     ⟨(blockIndex 239), (blockIndex 246), mark239, mark246, template364, [
       (EN.Certificate.SharedKeys.v42436, maskMove578), (EN.Certificate.SharedKeys.v46294,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 247), mark239, mark247, template364, [
       (EN.Certificate.SharedKeys.v42434, maskMove578), (EN.Certificate.SharedKeys.v46286,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 248), mark239, mark248, template364, [
       (EN.Certificate.SharedKeys.v42435, maskMove578), (EN.Certificate.SharedKeys.v46277,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 249), mark239, mark249, template364, [
       (EN.Certificate.SharedKeys.v42393, maskMove578), (EN.Certificate.SharedKeys.v46301,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 250), mark239, mark250, template364, [
       (EN.Certificate.SharedKeys.v42432, maskMove578), (EN.Certificate.SharedKeys.v46321,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 251), mark239, mark251, template364, [
       (EN.Certificate.SharedKeys.v42414, maskMove578), (EN.Certificate.SharedKeys.v46307,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 252), mark239, mark252, template364, [
       (EN.Certificate.SharedKeys.v42433, maskMove578), (EN.Certificate.SharedKeys.v46322,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives10848

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 205), mark14, mark205, template82, [
      (EN.Certificate.SharedKeys.v22446, maskMove301), (EN.Certificate.SharedKeys.v23881,
      maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 206), mark14, mark206, template82, [
       (EN.Certificate.SharedKeys.v22454, maskMove301), (EN.Certificate.SharedKeys.v23888,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 208), mark14, mark208, template82, [
       (EN.Certificate.SharedKeys.v22461, maskMove301), (EN.Certificate.SharedKeys.v23894,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 209), mark14, mark209, template82, [
       (EN.Certificate.SharedKeys.v22438, maskMove301), (EN.Certificate.SharedKeys.v23874,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 210), mark14, mark210, template82, [
       (EN.Certificate.SharedKeys.v22465, maskMove301), (EN.Certificate.SharedKeys.v23899,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 212), mark14, mark212, template82, [
       (EN.Certificate.SharedKeys.v22463, maskMove301), (EN.Certificate.SharedKeys.v23896,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 213), mark14, mark213, template82, [
       (EN.Certificate.SharedKeys.v22466, maskMove301), (EN.Certificate.SharedKeys.v23900,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 214), mark14, mark214, template82, [
       (EN.Certificate.SharedKeys.v22464, maskMove301), (EN.Certificate.SharedKeys.v23897,
       maskMove835)]⟩,
     ⟨(blockIndex 14), (blockIndex 234), mark14, mark234, template85, [
       (EN.Certificate.SharedKeys.v23079, maskMove342), (EN.Certificate.SharedKeys.v24019,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 236), mark14, mark236, template85, [
       (EN.Certificate.SharedKeys.v23088, maskMove342), (EN.Certificate.SharedKeys.v24027,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 237), mark14, mark237, template85, [
       (EN.Certificate.SharedKeys.v23094, maskMove342), (EN.Certificate.SharedKeys.v24032,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 238), mark14, mark238, template85, [
       (EN.Certificate.SharedKeys.v23098, maskMove342), (EN.Certificate.SharedKeys.v24037,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 239), mark14, mark239, template85, [
       (EN.Certificate.SharedKeys.v23099, maskMove342), (EN.Certificate.SharedKeys.v24038,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 240), mark14, mark240, template85, [
       (EN.Certificate.SharedKeys.v23096, maskMove342), (EN.Certificate.SharedKeys.v24034,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 243), mark14, mark243, template85, [
       (EN.Certificate.SharedKeys.v23097, maskMove342), (EN.Certificate.SharedKeys.v24035,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 244), mark14, mark244, template86, [
       (EN.Certificate.SharedKeys.v23130, maskMove343), (EN.Certificate.SharedKeys.v24064,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 246), mark14, mark246, template86, [
       (EN.Certificate.SharedKeys.v23139, maskMove343), (EN.Certificate.SharedKeys.v24072,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 247), mark14, mark247, template86, [
       (EN.Certificate.SharedKeys.v23145, maskMove343), (EN.Certificate.SharedKeys.v24077,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 248), mark14, mark248, template86, [
       (EN.Certificate.SharedKeys.v23121, maskMove343), (EN.Certificate.SharedKeys.v24056,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 249), mark14, mark249, template86, [
       (EN.Certificate.SharedKeys.v23149, maskMove343), (EN.Certificate.SharedKeys.v24082,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 250), mark14, mark250, template86, [
       (EN.Certificate.SharedKeys.v23150, maskMove343), (EN.Certificate.SharedKeys.v24083,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 251), mark14, mark251, template86, [
       (EN.Certificate.SharedKeys.v23147, maskMove343), (EN.Certificate.SharedKeys.v24079,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 254), mark14, mark254, template86, [
       (EN.Certificate.SharedKeys.v23148, maskMove343), (EN.Certificate.SharedKeys.v24080,
       maskMove868)]⟩,
     ⟨(blockIndex 14), (blockIndex 316), mark14, mark316, template89, [
       (EN.Certificate.SharedKeys.v23423, maskMove468), (EN.Certificate.SharedKeys.v24100,
       maskMove987)]⟩,
     ⟨(blockIndex 14), (blockIndex 319), mark14, mark319, template89, [
       (EN.Certificate.SharedKeys.v23430, maskMove468), (EN.Certificate.SharedKeys.v24106,
       maskMove987)]⟩,
     ⟨(blockIndex 14), (blockIndex 320), mark14, mark320, template89, [
       (EN.Certificate.SharedKeys.v23434, maskMove468), (EN.Certificate.SharedKeys.v24110,
       maskMove987)]⟩,
     ⟨(blockIndex 14), (blockIndex 322), mark14, mark322, template89, [
       (EN.Certificate.SharedKeys.v23432, maskMove468), (EN.Certificate.SharedKeys.v24103,
       maskMove990)]⟩,
     ⟨(blockIndex 14), (blockIndex 326), mark14, mark326, template89, [
       (EN.Certificate.SharedKeys.v23433, maskMove468), (EN.Certificate.SharedKeys.v24108,
       maskMove987)]⟩,
     ⟨(blockIndex 14), (blockIndex 327), mark14, mark327, template90, [
       (EN.Certificate.SharedKeys.v23457, maskMove470), (EN.Certificate.SharedKeys.v24119,
       maskMove993)]⟩,
     ⟨(blockIndex 14), (blockIndex 330), mark14, mark330, template90, [
       (EN.Certificate.SharedKeys.v23464, maskMove470), (EN.Certificate.SharedKeys.v24125,
       maskMove993)]⟩,
     ⟨(blockIndex 14), (blockIndex 331), mark14, mark331, template90, [
       (EN.Certificate.SharedKeys.v23450, maskMove470), (EN.Certificate.SharedKeys.v24115,
       maskMove993)]⟩,
     ⟨(blockIndex 14), (blockIndex 332), mark14, mark332, template90, [
       (EN.Certificate.SharedKeys.v23468, maskMove470), (EN.Certificate.SharedKeys.v24129,
       maskMove993)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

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

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 334), mark14, mark334, template90, [
      (EN.Certificate.SharedKeys.v23466, maskMove470), (EN.Certificate.SharedKeys.v24122,
      maskMove996)]⟩,
     ⟨(blockIndex 14), (blockIndex 338), mark14, mark338, template90, [
       (EN.Certificate.SharedKeys.v23467, maskMove470), (EN.Certificate.SharedKeys.v24127,
       maskMove993)]⟩,
     ⟨(blockIndex 15), (blockIndex 15), mark15, mark15, template64, [
       (EN.Certificate.SharedKeys.v16172, maskMove142), (EN.Certificate.SharedKeys.v21735,
       maskMove680)]⟩,
     ⟨(blockIndex 15), (blockIndex 16), mark15, mark16, template65, [
       (EN.Certificate.SharedKeys.v04683, maskMove7)]⟩,
     ⟨(blockIndex 15), (blockIndex 17), mark15, mark17, template64, [
       (EN.Certificate.SharedKeys.v16173, maskMove140), (EN.Certificate.SharedKeys.v21738,
       maskMove680)]⟩,
     ⟨(blockIndex 15), (blockIndex 22), mark15, mark22, template66, [
       (EN.Certificate.SharedKeys.v04656, maskMove7)]⟩,
     ⟨(blockIndex 15), (blockIndex 23), mark15, mark23, template67, [
       (EN.Certificate.SharedKeys.v16487, maskMove144), (EN.Certificate.SharedKeys.v22398,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 24), mark15, mark24, template66, [
       (EN.Certificate.SharedKeys.v04655, maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 25), mark15, mark25, template67, [
       (EN.Certificate.SharedKeys.v16493, maskMove144), (EN.Certificate.SharedKeys.v22406,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 28), mark15, mark28, template66, [
       (EN.Certificate.SharedKeys.v04676, maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 29), mark15, mark29, template67, [
       (EN.Certificate.SharedKeys.v16499, maskMove143), (EN.Certificate.SharedKeys.v22414,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 30), mark15, mark30, template66, [
       (EN.Certificate.SharedKeys.v04682, maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 31), mark15, mark31, template67, [
       (EN.Certificate.SharedKeys.v16500, maskMove144), (EN.Certificate.SharedKeys.v22417,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 34), mark15, mark34, template67, [
       (EN.Certificate.SharedKeys.v16501, maskMove144), (EN.Certificate.SharedKeys.v22415,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 35), mark15, mark35, template66, [
       (EN.Certificate.SharedKeys.v04681, maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 36), mark15, mark36, template67, [
       (EN.Certificate.SharedKeys.v16502, maskMove144), (EN.Certificate.SharedKeys.v22418,
       maskMove682)]⟩,
     ⟨(blockIndex 15), (blockIndex 37), mark15, mark37, template68, [
       (EN.Certificate.SharedKeys.v16644, maskMove147), (EN.Certificate.SharedKeys.v22446,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 38), mark15, mark38, template68, [
       (EN.Certificate.SharedKeys.v16651, maskMove147), (EN.Certificate.SharedKeys.v22454,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 40), mark15, mark40, template68, [
       (EN.Certificate.SharedKeys.v16662, maskMove146), (EN.Certificate.SharedKeys.v22462,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 41), mark15, mark41, template68, [
       (EN.Certificate.SharedKeys.v16657, maskMove147), (EN.Certificate.SharedKeys.v22438,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 42), mark15, mark42, template68, [
       (EN.Certificate.SharedKeys.v16663, maskMove147), (EN.Certificate.SharedKeys.v22465,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 44), mark15, mark44, template68, [
       (EN.Certificate.SharedKeys.v16664, maskMove147), (EN.Certificate.SharedKeys.v22463,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 45), mark15, mark45, template68, [
       (EN.Certificate.SharedKeys.v16665, maskMove147), (EN.Certificate.SharedKeys.v22466,
       maskMove684)]⟩,
     ⟨(blockIndex 15), (blockIndex 70), mark15, mark70, template72, [
       (EN.Certificate.SharedKeys.v17826, maskMove169), (EN.Certificate.SharedKeys.v23079,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 72), mark15, mark72, template72, [
       (EN.Certificate.SharedKeys.v17833, maskMove169), (EN.Certificate.SharedKeys.v23088,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 73), mark15, mark73, template72, [
       (EN.Certificate.SharedKeys.v17838, maskMove168), (EN.Certificate.SharedKeys.v23095,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 74), mark15, mark74, template72, [
       (EN.Certificate.SharedKeys.v17839, maskMove169), (EN.Certificate.SharedKeys.v23098,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 75), mark15, mark75, template72, [
       (EN.Certificate.SharedKeys.v17840, maskMove169), (EN.Certificate.SharedKeys.v23099,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 76), mark15, mark76, template72, [
       (EN.Certificate.SharedKeys.v17841, maskMove169), (EN.Certificate.SharedKeys.v23096,
       maskMove701)]⟩,
     ⟨(blockIndex 15), (blockIndex 79), mark15, mark79, template73, [
       (EN.Certificate.SharedKeys.v17898, maskMove171), (EN.Certificate.SharedKeys.v23130,
       maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 81), mark15, mark81, template73, [
       (EN.Certificate.SharedKeys.v17904, maskMove171), (EN.Certificate.SharedKeys.v23139,
       maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 82), mark15, mark82, template73, [
       (EN.Certificate.SharedKeys.v17909, maskMove170), (EN.Certificate.SharedKeys.v23146,
       maskMove702)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10880


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 239), (blockIndex 253), mark239, mark253, template364, [
      (EN.Certificate.SharedKeys.v42417, maskMove579), (EN.Certificate.SharedKeys.v46310,
      maskMove1161)]⟩,
     ⟨(blockIndex 239), (blockIndex 254), mark239, mark254, template364, [
       (EN.Certificate.SharedKeys.v42437, maskMove578), (EN.Certificate.SharedKeys.v46324,
       maskMove1160)]⟩,
     ⟨(blockIndex 239), (blockIndex 278), mark239, mark278, template365, [
       (EN.Certificate.SharedKeys.v42224, maskMove604), (EN.Certificate.SharedKeys.v46657,
       maskMove1198)]⟩,
     ⟨(blockIndex 239), (blockIndex 280), mark239, mark280, template365, [
       (EN.Certificate.SharedKeys.v42227, maskMove605), (EN.Certificate.SharedKeys.v46642,
       maskMove1197)]⟩,
     ⟨(blockIndex 239), (blockIndex 281), mark239, mark281, template365, [
       (EN.Certificate.SharedKeys.v42231, maskMove605), (EN.Certificate.SharedKeys.v46658,
       maskMove1198)]⟩,
     ⟨(blockIndex 239), (blockIndex 282), mark239, mark282, template365, [
       (EN.Certificate.SharedKeys.v42233, maskMove605), (EN.Certificate.SharedKeys.v46649,
       maskMove1197)]⟩,
     ⟨(blockIndex 239), (blockIndex 283), mark239, mark283, template365, [
       (EN.Certificate.SharedKeys.v42230, maskMove605), (EN.Certificate.SharedKeys.v46654,
       maskMove1197)]⟩,
     ⟨(blockIndex 239), (blockIndex 284), mark239, mark284, template366, [
       (EN.Certificate.SharedKeys.v46467, maskMove607), (EN.Certificate.SharedKeys.v46687,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 285), mark239, mark285, template366, [
       (EN.Certificate.SharedKeys.v46481, maskMove606), (EN.Certificate.SharedKeys.v46700,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 286), mark239, mark286, template366, [
       (EN.Certificate.SharedKeys.v46490, maskMove607), (EN.Certificate.SharedKeys.v46712,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 287), mark239, mark287, template366, [
       (EN.Certificate.SharedKeys.v46487, maskMove607), (EN.Certificate.SharedKeys.v46723,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 288), mark239, mark288, template366, [
       (EN.Certificate.SharedKeys.v46463, maskMove606), (EN.Certificate.SharedKeys.v46673,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 289), mark239, mark289, template366, [
       (EN.Certificate.SharedKeys.v46454, maskMove607), (EN.Certificate.SharedKeys.v46775,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 290), mark239, mark290, template366, [
       (EN.Certificate.SharedKeys.v46483, maskMove607), (EN.Certificate.SharedKeys.v46777,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 291), mark239, mark291, template366, [
       (EN.Certificate.SharedKeys.v46473, maskMove607), (EN.Certificate.SharedKeys.v46742,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 292), mark239, mark292, template366, [
       (EN.Certificate.SharedKeys.v46485, maskMove607), (EN.Certificate.SharedKeys.v46778,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 293), mark239, mark293, template366, [
       (EN.Certificate.SharedKeys.v46491, maskMove607), (EN.Certificate.SharedKeys.v46750,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 294), mark239, mark294, template366, [
       (EN.Certificate.SharedKeys.v46488, maskMove607), (EN.Certificate.SharedKeys.v46757,
       maskMove1199)]⟩,
     ⟨(blockIndex 239), (blockIndex 300), mark239, mark300, template367, [
       (EN.Certificate.SharedKeys.v42265, maskMove645), (EN.Certificate.SharedKeys.v46659,
       maskMove1246)]⟩,
     ⟨(blockIndex 239), (blockIndex 302), mark239, mark302, template367, [
       (EN.Certificate.SharedKeys.v42248, maskMove645), (EN.Certificate.SharedKeys.v46643,
       maskMove1245)]⟩,
     ⟨(blockIndex 239), (blockIndex 303), mark239, mark303, template367, [
       (EN.Certificate.SharedKeys.v42267, maskMove646), (EN.Certificate.SharedKeys.v46650,
       maskMove1245)]⟩,
     ⟨(blockIndex 239), (blockIndex 304), mark239, mark304, template367, [
       (EN.Certificate.SharedKeys.v42260, maskMove645), (EN.Certificate.SharedKeys.v46655,
       maskMove1245)]⟩,
     ⟨(blockIndex 239), (blockIndex 305), mark239, mark305, template368, [
       (EN.Certificate.SharedKeys.v46482, maskMove647), (EN.Certificate.SharedKeys.v46701,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 306), mark239, mark306, template368, [
       (EN.Certificate.SharedKeys.v46469, maskMove648), (EN.Certificate.SharedKeys.v46688,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 307), mark239, mark307, template368, [
       (EN.Certificate.SharedKeys.v46491, maskMove647), (EN.Certificate.SharedKeys.v46713,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 308), mark239, mark308, template368, [
       (EN.Certificate.SharedKeys.v46498, maskMove647), (EN.Certificate.SharedKeys.v46724,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 309), mark239, mark309, template368, [
       (EN.Certificate.SharedKeys.v46464, maskMove647), (EN.Certificate.SharedKeys.v46674,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 310), mark239, mark310, template368, [
       (EN.Certificate.SharedKeys.v46457, maskMove648), (EN.Certificate.SharedKeys.v46776,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 311), mark239, mark311, template368, [
       (EN.Certificate.SharedKeys.v46499, maskMove648), (EN.Certificate.SharedKeys.v46779,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 312), mark239, mark312, template368, [
       (EN.Certificate.SharedKeys.v46485, maskMove648), (EN.Certificate.SharedKeys.v46778,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 313), mark239, mark313, template368, [
       (EN.Certificate.SharedKeys.v46476, maskMove648), (EN.Certificate.SharedKeys.v46743,
       maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 314), mark239, mark314, template368, [
       (EN.Certificate.SharedKeys.v46503, maskMove648), (EN.Certificate.SharedKeys.v46751,
       maskMove1247)]⟩] (by checked_rfl)

end Representatives10880

namespace Representatives10912


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 239), (blockIndex 315), mark239, mark315, template368, [
      (EN.Certificate.SharedKeys.v46501, maskMove648), (EN.Certificate.SharedKeys.v46758,
      maskMove1247)]⟩,
     ⟨(blockIndex 239), (blockIndex 316), mark239, mark316, template369, [
       (EN.Certificate.SharedKeys.v43095, maskMove651), (EN.Certificate.SharedKeys.v46934,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 317), mark239, mark317, template369, [
       (EN.Certificate.SharedKeys.v43098, maskMove651), (EN.Certificate.SharedKeys.v46935,
       maskMove1251)]⟩,
     ⟨(blockIndex 239), (blockIndex 318), mark239, mark318, template369, [
       (EN.Certificate.SharedKeys.v43102, maskMove651), (EN.Certificate.SharedKeys.v46941,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 319), mark239, mark319, template369, [
       (EN.Certificate.SharedKeys.v43100, maskMove651), (EN.Certificate.SharedKeys.v46946,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 320), mark239, mark320, template369, [
       (EN.Certificate.SharedKeys.v43088, maskMove651), (EN.Certificate.SharedKeys.v46957,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 321), mark239, mark321, template369, [
       (EN.Certificate.SharedKeys.v43094, maskMove651), (EN.Certificate.SharedKeys.v46958,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 322), mark239, mark322, template369, [
       (EN.Certificate.SharedKeys.v43095, maskMove653), (EN.Certificate.SharedKeys.v46907,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 323), mark239, mark323, template369, [
       (EN.Certificate.SharedKeys.v43097, maskMove651), (EN.Certificate.SharedKeys.v46959,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 324), mark239, mark324, template369, [
       (EN.Certificate.SharedKeys.v43098, maskMove653), (EN.Certificate.SharedKeys.v46908,
       maskMove1251)]⟩,
     ⟨(blockIndex 239), (blockIndex 325), mark239, mark325, template369, [
       (EN.Certificate.SharedKeys.v43102, maskMove653), (EN.Certificate.SharedKeys.v46917,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 326), mark239, mark326, template369, [
       (EN.Certificate.SharedKeys.v43100, maskMove653), (EN.Certificate.SharedKeys.v46925,
       maskMove1250)]⟩,
     ⟨(blockIndex 239), (blockIndex 327), mark239, mark327, template370, [
       (EN.Certificate.SharedKeys.v46866, maskMove659), (EN.Certificate.SharedKeys.v47022,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 328), mark239, mark328, template370, [
       (EN.Certificate.SharedKeys.v46869, maskMove660), (EN.Certificate.SharedKeys.v47023,
       maskMove1257)]⟩,
     ⟨(blockIndex 239), (blockIndex 329), mark239, mark329, template370, [
       (EN.Certificate.SharedKeys.v46878, maskMove659), (EN.Certificate.SharedKeys.v47029,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 330), mark239, mark330, template370, [
       (EN.Certificate.SharedKeys.v46876, maskMove659), (EN.Certificate.SharedKeys.v47034,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 331), mark239, mark331, template370, [
       (EN.Certificate.SharedKeys.v46863, maskMove657), (EN.Certificate.SharedKeys.v46971,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 332), mark239, mark332, template370, [
       (EN.Certificate.SharedKeys.v46858, maskMove659), (EN.Certificate.SharedKeys.v47045,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 333), mark239, mark333, template370, [
       (EN.Certificate.SharedKeys.v46872, maskMove659), (EN.Certificate.SharedKeys.v47046,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 334), mark239, mark334, template370, [
       (EN.Certificate.SharedKeys.v46866, maskMove661), (EN.Certificate.SharedKeys.v46995,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 335), mark239, mark335, template370, [
       (EN.Certificate.SharedKeys.v46874, maskMove659), (EN.Certificate.SharedKeys.v47047,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 336), mark239, mark336, template370, [
       (EN.Certificate.SharedKeys.v46869, maskMove662), (EN.Certificate.SharedKeys.v46996,
       maskMove1257)]⟩,
     ⟨(blockIndex 239), (blockIndex 337), mark239, mark337, template370, [
       (EN.Certificate.SharedKeys.v46878, maskMove661), (EN.Certificate.SharedKeys.v47005,
       maskMove1256)]⟩,
     ⟨(blockIndex 239), (blockIndex 338), mark239, mark338, template370, [
       (EN.Certificate.SharedKeys.v46876, maskMove661), (EN.Certificate.SharedKeys.v47013,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 240), mark240, mark240, template363, [
       (EN.Certificate.SharedKeys.v36440, maskMove576), (EN.Certificate.SharedKeys.v45747,
       maskMove1157)]⟩,
     ⟨(blockIndex 240), (blockIndex 242), mark240, mark242, template363, [
       (EN.Certificate.SharedKeys.v36442, maskMove576), (EN.Certificate.SharedKeys.v45750,
       maskMove1157)]⟩,
     ⟨(blockIndex 240), (blockIndex 243), mark240, mark243, template363, [
       (EN.Certificate.SharedKeys.v36445, maskMove576), (EN.Certificate.SharedKeys.v45755,
       maskMove1157)]⟩,
     ⟨(blockIndex 240), (blockIndex 244), mark240, mark244, template364, [
       (EN.Certificate.SharedKeys.v42401, maskMove578), (EN.Certificate.SharedKeys.v46263,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 245), mark240, mark245, template364, [
       (EN.Certificate.SharedKeys.v42405, maskMove579), (EN.Certificate.SharedKeys.v46266,
       maskMove1161)]⟩,
     ⟨(blockIndex 240), (blockIndex 246), mark240, mark246, template364, [
       (EN.Certificate.SharedKeys.v42429, maskMove578), (EN.Certificate.SharedKeys.v46293,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 247), mark240, mark247, template364, [
       (EN.Certificate.SharedKeys.v42427, maskMove578), (EN.Certificate.SharedKeys.v46285,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 248), mark240, mark248, template364, [
       (EN.Certificate.SharedKeys.v42428, maskMove578), (EN.Certificate.SharedKeys.v46276,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives10912

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives10944


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 240), (blockIndex 249), mark240, mark249, template364, [
      (EN.Certificate.SharedKeys.v42392, maskMove578), (EN.Certificate.SharedKeys.v46300,
      maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 250), mark240, mark250, template364, [
       (EN.Certificate.SharedKeys.v42424, maskMove578), (EN.Certificate.SharedKeys.v46315,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 251), mark240, mark251, template364, [
       (EN.Certificate.SharedKeys.v42413, maskMove578), (EN.Certificate.SharedKeys.v46306,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 252), mark240, mark252, template364, [
       (EN.Certificate.SharedKeys.v42426, maskMove578), (EN.Certificate.SharedKeys.v46317,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 253), mark240, mark253, template364, [
       (EN.Certificate.SharedKeys.v42416, maskMove579), (EN.Certificate.SharedKeys.v46309,
       maskMove1161)]⟩,
     ⟨(blockIndex 240), (blockIndex 254), mark240, mark254, template364, [
       (EN.Certificate.SharedKeys.v42430, maskMove578), (EN.Certificate.SharedKeys.v46319,
       maskMove1160)]⟩,
     ⟨(blockIndex 240), (blockIndex 280), mark240, mark280, template365, [
       (EN.Certificate.SharedKeys.v42244, maskMove604), (EN.Certificate.SharedKeys.v46638,
       maskMove1198)]⟩,
     ⟨(blockIndex 240), (blockIndex 282), mark240, mark282, template365, [
       (EN.Certificate.SharedKeys.v42250, maskMove605), (EN.Certificate.SharedKeys.v46639,
       maskMove1198)]⟩,
     ⟨(blockIndex 240), (blockIndex 283), mark240, mark283, template365, [
       (EN.Certificate.SharedKeys.v42247, maskMove605), (EN.Certificate.SharedKeys.v46640,
       maskMove1198)]⟩,
     ⟨(blockIndex 240), (blockIndex 284), mark240, mark284, template366, [
       (EN.Certificate.SharedKeys.v46468, maskMove607), (EN.Certificate.SharedKeys.v46683,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 285), mark240, mark285, template366, [
       (EN.Certificate.SharedKeys.v46478, maskMove606), (EN.Certificate.SharedKeys.v46696,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 286), mark240, mark286, template366, [
       (EN.Certificate.SharedKeys.v46487, maskMove606), (EN.Certificate.SharedKeys.v46708,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 287), mark240, mark287, template366, [
       (EN.Certificate.SharedKeys.v46495, maskMove607), (EN.Certificate.SharedKeys.v46719,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 288), mark240, mark288, template366, [
       (EN.Certificate.SharedKeys.v46459, maskMove606), (EN.Certificate.SharedKeys.v46669,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 289), mark240, mark289, template366, [
       (EN.Certificate.SharedKeys.v46455, maskMove607), (EN.Certificate.SharedKeys.v46762,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 290), mark240, mark290, template366, [
       (EN.Certificate.SharedKeys.v46484, maskMove607), (EN.Certificate.SharedKeys.v46763,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 291), mark240, mark291, template366, [
       (EN.Certificate.SharedKeys.v46474, maskMove607), (EN.Certificate.SharedKeys.v46738,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 292), mark240, mark292, template366, [
       (EN.Certificate.SharedKeys.v46493, maskMove607), (EN.Certificate.SharedKeys.v46764,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 293), mark240, mark293, template366, [
       (EN.Certificate.SharedKeys.v46498, maskMove607), (EN.Certificate.SharedKeys.v46746,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 294), mark240, mark294, template366, [
       (EN.Certificate.SharedKeys.v46496, maskMove607), (EN.Certificate.SharedKeys.v46753,
       maskMove1199)]⟩,
     ⟨(blockIndex 240), (blockIndex 303), mark240, mark303, template367, [
       (EN.Certificate.SharedKeys.v42273, maskMove645), (EN.Certificate.SharedKeys.v46646,
       maskMove1246)]⟩,
     ⟨(blockIndex 240), (blockIndex 304), mark240, mark304, template367, [
       (EN.Certificate.SharedKeys.v42262, maskMove645), (EN.Certificate.SharedKeys.v46647,
       maskMove1246)]⟩,
     ⟨(blockIndex 240), (blockIndex 305), mark240, mark305, template368, [
       (EN.Certificate.SharedKeys.v46479, maskMove647), (EN.Certificate.SharedKeys.v46697,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 306), mark240, mark306, template368, [
       (EN.Certificate.SharedKeys.v46470, maskMove648), (EN.Certificate.SharedKeys.v46684,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 307), mark240, mark307, template368, [
       (EN.Certificate.SharedKeys.v46488, maskMove647), (EN.Certificate.SharedKeys.v46709,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 308), mark240, mark308, template368, [
       (EN.Certificate.SharedKeys.v46496, maskMove647), (EN.Certificate.SharedKeys.v46720,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 309), mark240, mark309, template368, [
       (EN.Certificate.SharedKeys.v46460, maskMove647), (EN.Certificate.SharedKeys.v46670,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 310), mark240, mark310, template368, [
       (EN.Certificate.SharedKeys.v46458, maskMove648), (EN.Certificate.SharedKeys.v46767,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 311), mark240, mark311, template368, [
       (EN.Certificate.SharedKeys.v46500, maskMove648), (EN.Certificate.SharedKeys.v46769,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 312), mark240, mark312, template368, [
       (EN.Certificate.SharedKeys.v46486, maskMove648), (EN.Certificate.SharedKeys.v46768,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 313), mark240, mark313, template368, [
       (EN.Certificate.SharedKeys.v46477, maskMove648), (EN.Certificate.SharedKeys.v46739,
       maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 314), mark240, mark314, template368, [
       (EN.Certificate.SharedKeys.v46501, maskMove647), (EN.Certificate.SharedKeys.v46747,
       maskMove1247)]⟩] (by checked_rfl)

end Representatives10944

namespace Representatives10976


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 240), (blockIndex 315), mark240, mark315, template368, [
      (EN.Certificate.SharedKeys.v46505, maskMove648), (EN.Certificate.SharedKeys.v46754,
      maskMove1247)]⟩,
     ⟨(blockIndex 240), (blockIndex 316), mark240, mark316, template369, [
       (EN.Certificate.SharedKeys.v43105, maskMove651), (EN.Certificate.SharedKeys.v46930,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 317), mark240, mark317, template369, [
       (EN.Certificate.SharedKeys.v43108, maskMove652), (EN.Certificate.SharedKeys.v46931,
       maskMove1251)]⟩,
     ⟨(blockIndex 240), (blockIndex 318), mark240, mark318, template369, [
       (EN.Certificate.SharedKeys.v43118, maskMove651), (EN.Certificate.SharedKeys.v46938,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 319), mark240, mark319, template369, [
       (EN.Certificate.SharedKeys.v43116, maskMove651), (EN.Certificate.SharedKeys.v46943,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 320), mark240, mark320, template369, [
       (EN.Certificate.SharedKeys.v43090, maskMove651), (EN.Certificate.SharedKeys.v46950,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 321), mark240, mark321, template369, [
       (EN.Certificate.SharedKeys.v43096, maskMove651), (EN.Certificate.SharedKeys.v46951,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 322), mark240, mark322, template369, [
       (EN.Certificate.SharedKeys.v43105, maskMove653), (EN.Certificate.SharedKeys.v46903,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 323), mark240, mark323, template369, [
       (EN.Certificate.SharedKeys.v43099, maskMove652), (EN.Certificate.SharedKeys.v46952,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 324), mark240, mark324, template369, [
       (EN.Certificate.SharedKeys.v43108, maskMove654), (EN.Certificate.SharedKeys.v46904,
       maskMove1251)]⟩,
     ⟨(blockIndex 240), (blockIndex 325), mark240, mark325, template369, [
       (EN.Certificate.SharedKeys.v43118, maskMove653), (EN.Certificate.SharedKeys.v46914,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 326), mark240, mark326, template369, [
       (EN.Certificate.SharedKeys.v43116, maskMove653), (EN.Certificate.SharedKeys.v46922,
       maskMove1250)]⟩,
     ⟨(blockIndex 240), (blockIndex 327), mark240, mark327, template370, [
       (EN.Certificate.SharedKeys.v46867, maskMove659), (EN.Certificate.SharedKeys.v47018,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 328), mark240, mark328, template370, [
       (EN.Certificate.SharedKeys.v46870, maskMove660), (EN.Certificate.SharedKeys.v47019,
       maskMove1257)]⟩,
     ⟨(blockIndex 240), (blockIndex 329), mark240, mark329, template370, [
       (EN.Certificate.SharedKeys.v46876, maskMove657), (EN.Certificate.SharedKeys.v47026,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 330), mark240, mark330, template370, [
       (EN.Certificate.SharedKeys.v46881, maskMove659), (EN.Certificate.SharedKeys.v47031,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 331), mark240, mark331, template370, [
       (EN.Certificate.SharedKeys.v46860, maskMove657), (EN.Certificate.SharedKeys.v46968,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 332), mark240, mark332, template370, [
       (EN.Certificate.SharedKeys.v46859, maskMove659), (EN.Certificate.SharedKeys.v47038,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 333), mark240, mark333, template370, [
       (EN.Certificate.SharedKeys.v46873, maskMove659), (EN.Certificate.SharedKeys.v47039,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 334), mark240, mark334, template370, [
       (EN.Certificate.SharedKeys.v46867, maskMove661), (EN.Certificate.SharedKeys.v46991,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 335), mark240, mark335, template370, [
       (EN.Certificate.SharedKeys.v46875, maskMove660), (EN.Certificate.SharedKeys.v47040,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 336), mark240, mark336, template370, [
       (EN.Certificate.SharedKeys.v46870, maskMove662), (EN.Certificate.SharedKeys.v46992,
       maskMove1257)]⟩,
     ⟨(blockIndex 240), (blockIndex 337), mark240, mark337, template370, [
       (EN.Certificate.SharedKeys.v46876, maskMove658), (EN.Certificate.SharedKeys.v47002,
       maskMove1256)]⟩,
     ⟨(blockIndex 240), (blockIndex 338), mark240, mark338, template370, [
       (EN.Certificate.SharedKeys.v46881, maskMove661), (EN.Certificate.SharedKeys.v47010,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 243), mark243, mark243, template363, [
       (EN.Certificate.SharedKeys.v36451, maskMove576), (EN.Certificate.SharedKeys.v45771,
       maskMove1157)]⟩,
     ⟨(blockIndex 243), (blockIndex 244), mark243, mark244, template364, [
       (EN.Certificate.SharedKeys.v42411, maskMove578), (EN.Certificate.SharedKeys.v46270,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 246), mark243, mark246, template364, [
       (EN.Certificate.SharedKeys.v42450, maskMove578), (EN.Certificate.SharedKeys.v46297,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 247), mark243, mark247, template364, [
       (EN.Certificate.SharedKeys.v42443, maskMove578), (EN.Certificate.SharedKeys.v46289,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 248), mark243, mark248, template364, [
       (EN.Certificate.SharedKeys.v42447, maskMove578), (EN.Certificate.SharedKeys.v46280,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 249), mark243, mark249, template364, [
       (EN.Certificate.SharedKeys.v42398, maskMove578), (EN.Certificate.SharedKeys.v46304,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 250), mark243, mark250, template364, [
       (EN.Certificate.SharedKeys.v42438, maskMove578), (EN.Certificate.SharedKeys.v46325,
       maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 251), mark243, mark251, template364, [
       (EN.Certificate.SharedKeys.v42422, maskMove578), (EN.Certificate.SharedKeys.v46313,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives10976

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11008


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 243), (blockIndex 254), mark243, mark254, template364, [
      (EN.Certificate.SharedKeys.v42452, maskMove578), (EN.Certificate.SharedKeys.v46330,
      maskMove1160)]⟩,
     ⟨(blockIndex 243), (blockIndex 283), mark243, mark283, template365, [
       (EN.Certificate.SharedKeys.v42259, maskMove604), (EN.Certificate.SharedKeys.v46652,
       maskMove1198)]⟩,
     ⟨(blockIndex 243), (blockIndex 284), mark243, mark284, template366, [
       (EN.Certificate.SharedKeys.v46471, maskMove607), (EN.Certificate.SharedKeys.v46685,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 285), mark243, mark285, template366, [
       (EN.Certificate.SharedKeys.v46480, maskMove606), (EN.Certificate.SharedKeys.v46698,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 286), mark243, mark286, template366, [
       (EN.Certificate.SharedKeys.v46489, maskMove606), (EN.Certificate.SharedKeys.v46710,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 287), mark243, mark287, template366, [
       (EN.Certificate.SharedKeys.v46497, maskMove606), (EN.Certificate.SharedKeys.v46721,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 288), mark243, mark288, template366, [
       (EN.Certificate.SharedKeys.v46461, maskMove606), (EN.Certificate.SharedKeys.v46671,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 289), mark243, mark289, template366, [
       (EN.Certificate.SharedKeys.v46461, maskMove607), (EN.Certificate.SharedKeys.v46771,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 290), mark243, mark290, template366, [
       (EN.Certificate.SharedKeys.v46489, maskMove607), (EN.Certificate.SharedKeys.v46772,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 291), mark243, mark291, template366, [
       (EN.Certificate.SharedKeys.v46480, maskMove607), (EN.Certificate.SharedKeys.v46740,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 292), mark243, mark292, template366, [
       (EN.Certificate.SharedKeys.v46502, maskMove607), (EN.Certificate.SharedKeys.v46773,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 293), mark243, mark293, template366, [
       (EN.Certificate.SharedKeys.v46502, maskMove606), (EN.Certificate.SharedKeys.v46748,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 294), mark243, mark294, template366, [
       (EN.Certificate.SharedKeys.v46506, maskMove606), (EN.Certificate.SharedKeys.v46755,
       maskMove1199)]⟩,
     ⟨(blockIndex 243), (blockIndex 316), mark243, mark316, template369, [
       (EN.Certificate.SharedKeys.v43111, maskMove651), (EN.Certificate.SharedKeys.v46932,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 318), mark243, mark318, template369, [
       (EN.Certificate.SharedKeys.v43125, maskMove651), (EN.Certificate.SharedKeys.v46939,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 319), mark243, mark319, template369, [
       (EN.Certificate.SharedKeys.v43121, maskMove651), (EN.Certificate.SharedKeys.v46944,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 320), mark243, mark320, template369, [
       (EN.Certificate.SharedKeys.v43092, maskMove651), (EN.Certificate.SharedKeys.v46954,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 321), mark243, mark321, template369, [
       (EN.Certificate.SharedKeys.v43101, maskMove651), (EN.Certificate.SharedKeys.v46955,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 322), mark243, mark322, template369, [
       (EN.Certificate.SharedKeys.v43111, maskMove653), (EN.Certificate.SharedKeys.v46905,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 325), mark243, mark325, template369, [
       (EN.Certificate.SharedKeys.v43125, maskMove653), (EN.Certificate.SharedKeys.v46915,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 326), mark243, mark326, template369, [
       (EN.Certificate.SharedKeys.v43121, maskMove653), (EN.Certificate.SharedKeys.v46923,
       maskMove1250)]⟩,
     ⟨(blockIndex 243), (blockIndex 327), mark243, mark327, template370, [
       (EN.Certificate.SharedKeys.v46871, maskMove659), (EN.Certificate.SharedKeys.v47020,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 329), mark243, mark329, template370, [
       (EN.Certificate.SharedKeys.v46877, maskMove657), (EN.Certificate.SharedKeys.v47027,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 330), mark243, mark330, template370, [
       (EN.Certificate.SharedKeys.v46882, maskMove657), (EN.Certificate.SharedKeys.v47032,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 331), mark243, mark331, template370, [
       (EN.Certificate.SharedKeys.v46861, maskMove657), (EN.Certificate.SharedKeys.v46969,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 332), mark243, mark332, template370, [
       (EN.Certificate.SharedKeys.v46861, maskMove659), (EN.Certificate.SharedKeys.v47042,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 333), mark243, mark333, template370, [
       (EN.Certificate.SharedKeys.v46877, maskMove659), (EN.Certificate.SharedKeys.v47043,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 334), mark243, mark334, template370, [
       (EN.Certificate.SharedKeys.v46871, maskMove661), (EN.Certificate.SharedKeys.v46993,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 337), mark243, mark337, template370, [
       (EN.Certificate.SharedKeys.v46877, maskMove658), (EN.Certificate.SharedKeys.v47003,
       maskMove1256)]⟩,
     ⟨(blockIndex 243), (blockIndex 338), mark243, mark338, template370, [
       (EN.Certificate.SharedKeys.v46882, maskMove658), (EN.Certificate.SharedKeys.v47011,
       maskMove1256)]⟩,
     ⟨(blockIndex 244), (blockIndex 244), mark244, mark244, template371, [
       (EN.Certificate.SharedKeys.v43018, maskMove580), (EN.Certificate.SharedKeys.v46332,
       maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 245), mark244, mark245, template371, [
       (EN.Certificate.SharedKeys.v43019, maskMove580), (EN.Certificate.SharedKeys.v46333,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives11008

namespace Representatives11040


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 244), (blockIndex 246), mark244, mark246, template371, [
      (EN.Certificate.SharedKeys.v43022, maskMove580), (EN.Certificate.SharedKeys.v46336,
      maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 247), mark244, mark247, template371, [
       (EN.Certificate.SharedKeys.v43020, maskMove580), (EN.Certificate.SharedKeys.v46335,
       maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 248), mark244, mark248, template371, [
       (EN.Certificate.SharedKeys.v43021, maskMove581), (EN.Certificate.SharedKeys.v46334,
       maskMove1163)]⟩,
     ⟨(blockIndex 244), (blockIndex 249), mark244, mark249, template371, [
       (EN.Certificate.SharedKeys.v43023, maskMove580), (EN.Certificate.SharedKeys.v46337,
       maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 250), mark244, mark250, template371, [
       (EN.Certificate.SharedKeys.v43025, maskMove580), (EN.Certificate.SharedKeys.v46339,
       maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 251), mark244, mark251, template371, [
       (EN.Certificate.SharedKeys.v43024, maskMove581), (EN.Certificate.SharedKeys.v46338,
       maskMove1163)]⟩,
     ⟨(blockIndex 244), (blockIndex 252), mark244, mark252, template371, [
       (EN.Certificate.SharedKeys.v43027, maskMove580), (EN.Certificate.SharedKeys.v46341,
       maskMove1162)]⟩,
     ⟨(blockIndex 244), (blockIndex 253), mark244, mark253, template371, [
       (EN.Certificate.SharedKeys.v43026, maskMove581), (EN.Certificate.SharedKeys.v46340,
       maskMove1163)]⟩,
     ⟨(blockIndex 244), (blockIndex 254), mark244, mark254, template371, [
       (EN.Certificate.SharedKeys.v43028, maskMove581), (EN.Certificate.SharedKeys.v46343,
       maskMove1163)]⟩,
     ⟨(blockIndex 244), (blockIndex 284), mark244, mark284, template372, [
       (EN.Certificate.SharedKeys.v46523, maskMove609), (EN.Certificate.SharedKeys.v46796,
       maskMove1201)]⟩,
     ⟨(blockIndex 244), (blockIndex 285), mark244, mark285, template372, [
       (EN.Certificate.SharedKeys.v46524, maskMove608), (EN.Certificate.SharedKeys.v46797,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 286), mark244, mark286, template372, [
       (EN.Certificate.SharedKeys.v46524, maskMove609), (EN.Certificate.SharedKeys.v46797,
       maskMove1201)]⟩,
     ⟨(blockIndex 244), (blockIndex 287), mark244, mark287, template372, [
       (EN.Certificate.SharedKeys.v46525, maskMove609), (EN.Certificate.SharedKeys.v46798,
       maskMove1201)]⟩,
     ⟨(blockIndex 244), (blockIndex 288), mark244, mark288, template372, [
       (EN.Certificate.SharedKeys.v46510, maskMove608), (EN.Certificate.SharedKeys.v46782,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 289), mark244, mark289, template372, [
       (EN.Certificate.SharedKeys.v46529, maskMove608), (EN.Certificate.SharedKeys.v46803,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 290), mark244, mark290, template372, [
       (EN.Certificate.SharedKeys.v46529, maskMove609), (EN.Certificate.SharedKeys.v46803,
       maskMove1201)]⟩,
     ⟨(blockIndex 244), (blockIndex 291), mark244, mark291, template372, [
       (EN.Certificate.SharedKeys.v46526, maskMove608), (EN.Certificate.SharedKeys.v46800,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 292), mark244, mark292, template372, [
       (EN.Certificate.SharedKeys.v46530, maskMove609), (EN.Certificate.SharedKeys.v46804,
       maskMove1201)]⟩,
     ⟨(blockIndex 244), (blockIndex 293), mark244, mark293, template372, [
       (EN.Certificate.SharedKeys.v46527, maskMove608), (EN.Certificate.SharedKeys.v46801,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 294), mark244, mark294, template372, [
       (EN.Certificate.SharedKeys.v46528, maskMove608), (EN.Certificate.SharedKeys.v46802,
       maskMove1200)]⟩,
     ⟨(blockIndex 244), (blockIndex 305), mark244, mark305, template373, [
       (EN.Certificate.SharedKeys.v46531, maskMove649), (EN.Certificate.SharedKeys.v46805,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 307), mark244, mark307, template373, [
       (EN.Certificate.SharedKeys.v46532, maskMove650), (EN.Certificate.SharedKeys.v46806,
       maskMove1249)]⟩,
     ⟨(blockIndex 244), (blockIndex 308), mark244, mark308, template373, [
       (EN.Certificate.SharedKeys.v46533, maskMove649), (EN.Certificate.SharedKeys.v46807,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 309), mark244, mark309, template373, [
       (EN.Certificate.SharedKeys.v46511, maskMove649), (EN.Certificate.SharedKeys.v46783,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 310), mark244, mark310, template373, [
       (EN.Certificate.SharedKeys.v46540, maskMove649), (EN.Certificate.SharedKeys.v46815,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 311), mark244, mark311, template373, [
       (EN.Certificate.SharedKeys.v46542, maskMove649), (EN.Certificate.SharedKeys.v46817,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 312), mark244, mark312, template373, [
       (EN.Certificate.SharedKeys.v46541, maskMove649), (EN.Certificate.SharedKeys.v46816,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 313), mark244, mark313, template373, [
       (EN.Certificate.SharedKeys.v46534, maskMove649), (EN.Certificate.SharedKeys.v46809,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 314), mark244, mark314, template373, [
       (EN.Certificate.SharedKeys.v46535, maskMove649), (EN.Certificate.SharedKeys.v46810,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 315), mark244, mark315, template373, [
       (EN.Certificate.SharedKeys.v46536, maskMove649), (EN.Certificate.SharedKeys.v46811,
       maskMove1248)]⟩,
     ⟨(blockIndex 244), (blockIndex 316), mark244, mark316, template374, [
       (EN.Certificate.SharedKeys.v46895, maskMove655), (EN.Certificate.SharedKeys.v47060,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 317), mark244, mark317, template374, [
       (EN.Certificate.SharedKeys.v46896, maskMove655), (EN.Certificate.SharedKeys.v47061,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives11040

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11072


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 244), (blockIndex 318), mark244, mark318, template374, [
      (EN.Certificate.SharedKeys.v46897, maskMove655), (EN.Certificate.SharedKeys.v47062,
      maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 319), mark244, mark319, template374, [
       (EN.Certificate.SharedKeys.v46898, maskMove655), (EN.Certificate.SharedKeys.v47063,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 320), mark244, mark320, template374, [
       (EN.Certificate.SharedKeys.v46906, maskMove655), (EN.Certificate.SharedKeys.v47071,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 321), mark244, mark321, template374, [
       (EN.Certificate.SharedKeys.v46907, maskMove655), (EN.Certificate.SharedKeys.v47072,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 322), mark244, mark322, template374, [
       (EN.Certificate.SharedKeys.v46899, maskMove655), (EN.Certificate.SharedKeys.v47064,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 323), mark244, mark323, template374, [
       (EN.Certificate.SharedKeys.v46908, maskMove655), (EN.Certificate.SharedKeys.v47073,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 324), mark244, mark324, template374, [
       (EN.Certificate.SharedKeys.v46900, maskMove655), (EN.Certificate.SharedKeys.v47065,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 325), mark244, mark325, template374, [
       (EN.Certificate.SharedKeys.v46901, maskMove655), (EN.Certificate.SharedKeys.v47066,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 326), mark244, mark326, template374, [
       (EN.Certificate.SharedKeys.v46902, maskMove655), (EN.Certificate.SharedKeys.v47067,
       maskMove1252)]⟩,
     ⟨(blockIndex 244), (blockIndex 327), mark244, mark327, template375, [
       (EN.Certificate.SharedKeys.v46983, maskMove663), (EN.Certificate.SharedKeys.v47122,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 328), mark244, mark328, template375, [
       (EN.Certificate.SharedKeys.v46984, maskMove663), (EN.Certificate.SharedKeys.v47123,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 329), mark244, mark329, template375, [
       (EN.Certificate.SharedKeys.v46985, maskMove663), (EN.Certificate.SharedKeys.v47124,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 330), mark244, mark330, template375, [
       (EN.Certificate.SharedKeys.v46986, maskMove663), (EN.Certificate.SharedKeys.v47125,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 331), mark244, mark331, template375, [
       (EN.Certificate.SharedKeys.v46962, maskMove663), (EN.Certificate.SharedKeys.v47103,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 332), mark244, mark332, template375, [
       (EN.Certificate.SharedKeys.v46994, maskMove663), (EN.Certificate.SharedKeys.v47133,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 333), mark244, mark333, template375, [
       (EN.Certificate.SharedKeys.v46995, maskMove663), (EN.Certificate.SharedKeys.v47134,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 334), mark244, mark334, template375, [
       (EN.Certificate.SharedKeys.v46987, maskMove663), (EN.Certificate.SharedKeys.v47126,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 335), mark244, mark335, template375, [
       (EN.Certificate.SharedKeys.v46996, maskMove663), (EN.Certificate.SharedKeys.v47135,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 336), mark244, mark336, template375, [
       (EN.Certificate.SharedKeys.v46988, maskMove663), (EN.Certificate.SharedKeys.v47127,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 337), mark244, mark337, template375, [
       (EN.Certificate.SharedKeys.v46989, maskMove663), (EN.Certificate.SharedKeys.v47128,
       maskMove1258)]⟩,
     ⟨(blockIndex 244), (blockIndex 338), mark244, mark338, template375, [
       (EN.Certificate.SharedKeys.v46990, maskMove663), (EN.Certificate.SharedKeys.v47129,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 246), mark246, mark246, template371, [
       (EN.Certificate.SharedKeys.v43045, maskMove580), (EN.Certificate.SharedKeys.v46344,
       maskMove1165)]⟩,
     ⟨(blockIndex 246), (blockIndex 247), mark246, mark247, template371, [
       (EN.Certificate.SharedKeys.v43031, maskMove580), (EN.Certificate.SharedKeys.v46345,
       maskMove1162)]⟩,
     ⟨(blockIndex 246), (blockIndex 248), mark246, mark248, template371, [
       (EN.Certificate.SharedKeys.v43038, maskMove581), (EN.Certificate.SharedKeys.v46335,
       maskMove1166)]⟩,
     ⟨(blockIndex 246), (blockIndex 249), mark246, mark249, template371, [
       (EN.Certificate.SharedKeys.v43046, maskMove580), (EN.Certificate.SharedKeys.v46349,
       maskMove1165)]⟩,
     ⟨(blockIndex 246), (blockIndex 250), mark246, mark250, template371, [
       (EN.Certificate.SharedKeys.v43048, maskMove580), (EN.Certificate.SharedKeys.v46350,
       maskMove1165)]⟩,
     ⟨(blockIndex 246), (blockIndex 251), mark246, mark251, template371, [
       (EN.Certificate.SharedKeys.v43047, maskMove581), (EN.Certificate.SharedKeys.v46347,
       maskMove1166)]⟩,
     ⟨(blockIndex 246), (blockIndex 254), mark246, mark254, template371, [
       (EN.Certificate.SharedKeys.v43049, maskMove581), (EN.Certificate.SharedKeys.v46348,
       maskMove1166)]⟩,
     ⟨(blockIndex 246), (blockIndex 285), mark246, mark285, template372, [
       (EN.Certificate.SharedKeys.v46532, maskMove609), (EN.Certificate.SharedKeys.v46806,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 287), mark246, mark287, template372, [
       (EN.Certificate.SharedKeys.v46533, maskMove609), (EN.Certificate.SharedKeys.v46807,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 288), mark246, mark288, template372, [
       (EN.Certificate.SharedKeys.v46512, maskMove608), (EN.Certificate.SharedKeys.v46784,
       maskMove1200)]⟩,
     ⟨(blockIndex 246), (blockIndex 289), mark246, mark289, template372, [
       (EN.Certificate.SharedKeys.v46541, maskMove609), (EN.Certificate.SharedKeys.v46816,
       maskMove1201)]⟩] (by checked_rfl)

end Representatives11072

namespace Representatives11104


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 246), (blockIndex 290), mark246, mark290, template372, [
      (EN.Certificate.SharedKeys.v46540, maskMove609), (EN.Certificate.SharedKeys.v46815,
      maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 291), mark246, mark291, template372, [
       (EN.Certificate.SharedKeys.v46537, maskMove609), (EN.Certificate.SharedKeys.v46812,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 292), mark246, mark292, template372, [
       (EN.Certificate.SharedKeys.v46542, maskMove609), (EN.Certificate.SharedKeys.v46817,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 293), mark246, mark293, template372, [
       (EN.Certificate.SharedKeys.v46538, maskMove609), (EN.Certificate.SharedKeys.v46813,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 294), mark246, mark294, template372, [
       (EN.Certificate.SharedKeys.v46539, maskMove609), (EN.Certificate.SharedKeys.v46814,
       maskMove1201)]⟩,
     ⟨(blockIndex 246), (blockIndex 316), mark246, mark316, template374, [
       (EN.Certificate.SharedKeys.v46897, maskMove655), (EN.Certificate.SharedKeys.v47062,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 318), mark246, mark318, template374, [
       (EN.Certificate.SharedKeys.v46909, maskMove655), (EN.Certificate.SharedKeys.v47074,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 319), mark246, mark319, template374, [
       (EN.Certificate.SharedKeys.v46910, maskMove655), (EN.Certificate.SharedKeys.v47075,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 320), mark246, mark320, template374, [
       (EN.Certificate.SharedKeys.v46916, maskMove655), (EN.Certificate.SharedKeys.v47080,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 321), mark246, mark321, template374, [
       (EN.Certificate.SharedKeys.v46917, maskMove655), (EN.Certificate.SharedKeys.v47081,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 322), mark246, mark322, template374, [
       (EN.Certificate.SharedKeys.v46911, maskMove655), (EN.Certificate.SharedKeys.v47066,
       maskMove1254)]⟩,
     ⟨(blockIndex 246), (blockIndex 325), mark246, mark325, template374, [
       (EN.Certificate.SharedKeys.v46912, maskMove655), (EN.Certificate.SharedKeys.v47076,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 326), mark246, mark326, template374, [
       (EN.Certificate.SharedKeys.v46913, maskMove655), (EN.Certificate.SharedKeys.v47077,
       maskMove1252)]⟩,
     ⟨(blockIndex 246), (blockIndex 327), mark246, mark327, template375, [
       (EN.Certificate.SharedKeys.v46985, maskMove663), (EN.Certificate.SharedKeys.v47124,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 329), mark246, mark329, template375, [
       (EN.Certificate.SharedKeys.v46997, maskMove663), (EN.Certificate.SharedKeys.v47136,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 330), mark246, mark330, template375, [
       (EN.Certificate.SharedKeys.v46998, maskMove663), (EN.Certificate.SharedKeys.v47137,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 331), mark246, mark331, template375, [
       (EN.Certificate.SharedKeys.v46963, maskMove663), (EN.Certificate.SharedKeys.v47104,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 332), mark246, mark332, template375, [
       (EN.Certificate.SharedKeys.v47004, maskMove663), (EN.Certificate.SharedKeys.v47142,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 333), mark246, mark333, template375, [
       (EN.Certificate.SharedKeys.v47005, maskMove663), (EN.Certificate.SharedKeys.v47143,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 334), mark246, mark334, template375, [
       (EN.Certificate.SharedKeys.v46999, maskMove663), (EN.Certificate.SharedKeys.v47128,
       maskMove1260)]⟩,
     ⟨(blockIndex 246), (blockIndex 337), mark246, mark337, template375, [
       (EN.Certificate.SharedKeys.v47000, maskMove663), (EN.Certificate.SharedKeys.v47138,
       maskMove1258)]⟩,
     ⟨(blockIndex 246), (blockIndex 338), mark246, mark338, template375, [
       (EN.Certificate.SharedKeys.v47001, maskMove663), (EN.Certificate.SharedKeys.v47139,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 247), mark247, mark247, template371, [
       (EN.Certificate.SharedKeys.v43029, maskMove580), (EN.Certificate.SharedKeys.v46344,
       maskMove1162)]⟩,
     ⟨(blockIndex 247), (blockIndex 248), mark247, mark248, template371, [
       (EN.Certificate.SharedKeys.v43030, maskMove581), (EN.Certificate.SharedKeys.v46336,
       maskMove1166)]⟩,
     ⟨(blockIndex 247), (blockIndex 249), mark247, mark249, template371, [
       (EN.Certificate.SharedKeys.v43032, maskMove580), (EN.Certificate.SharedKeys.v46346,
       maskMove1162)]⟩,
     ⟨(blockIndex 247), (blockIndex 250), mark247, mark250, template371, [
       (EN.Certificate.SharedKeys.v43034, maskMove580), (EN.Certificate.SharedKeys.v46348,
       maskMove1162)]⟩,
     ⟨(blockIndex 247), (blockIndex 251), mark247, mark251, template371, [
       (EN.Certificate.SharedKeys.v43033, maskMove581), (EN.Certificate.SharedKeys.v46347,
       maskMove1163)]⟩,
     ⟨(blockIndex 247), (blockIndex 254), mark247, mark254, template371, [
       (EN.Certificate.SharedKeys.v43035, maskMove581), (EN.Certificate.SharedKeys.v46350,
       maskMove1163)]⟩,
     ⟨(blockIndex 247), (blockIndex 287), mark247, mark287, template372, [
       (EN.Certificate.SharedKeys.v46543, maskMove609), (EN.Certificate.SharedKeys.v46818,
       maskMove1201)]⟩,
     ⟨(blockIndex 247), (blockIndex 288), mark247, mark288, template372, [
       (EN.Certificate.SharedKeys.v46513, maskMove608), (EN.Certificate.SharedKeys.v46785,
       maskMove1200)]⟩,
     ⟨(blockIndex 247), (blockIndex 289), mark247, mark289, template372, [
       (EN.Certificate.SharedKeys.v46547, maskMove608), (EN.Certificate.SharedKeys.v46823,
       maskMove1200)]⟩,
     ⟨(blockIndex 247), (blockIndex 290), mark247, mark290, template372, [
       (EN.Certificate.SharedKeys.v46547, maskMove609), (EN.Certificate.SharedKeys.v46823,
       maskMove1201)]⟩] (by checked_rfl)

end Representatives11104

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11136


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 247), (blockIndex 291), mark247, mark291, template372, [
      (EN.Certificate.SharedKeys.v46544, maskMove608), (EN.Certificate.SharedKeys.v46820,
      maskMove1200)]⟩,
     ⟨(blockIndex 247), (blockIndex 292), mark247, mark292, template372, [
       (EN.Certificate.SharedKeys.v46548, maskMove609), (EN.Certificate.SharedKeys.v46824,
       maskMove1201)]⟩,
     ⟨(blockIndex 247), (blockIndex 293), mark247, mark293, template372, [
       (EN.Certificate.SharedKeys.v46545, maskMove608), (EN.Certificate.SharedKeys.v46821,
       maskMove1200)]⟩,
     ⟨(blockIndex 247), (blockIndex 294), mark247, mark294, template372, [
       (EN.Certificate.SharedKeys.v46546, maskMove608), (EN.Certificate.SharedKeys.v46822,
       maskMove1200)]⟩,
     ⟨(blockIndex 247), (blockIndex 316), mark247, mark316, template374, [
       (EN.Certificate.SharedKeys.v46898, maskMove655), (EN.Certificate.SharedKeys.v47063,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 318), mark247, mark318, template374, [
       (EN.Certificate.SharedKeys.v46910, maskMove655), (EN.Certificate.SharedKeys.v47075,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 319), mark247, mark319, template374, [
       (EN.Certificate.SharedKeys.v46918, maskMove655), (EN.Certificate.SharedKeys.v47082,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 320), mark247, mark320, template374, [
       (EN.Certificate.SharedKeys.v46924, maskMove655), (EN.Certificate.SharedKeys.v47086,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 321), mark247, mark321, template374, [
       (EN.Certificate.SharedKeys.v46925, maskMove655), (EN.Certificate.SharedKeys.v47087,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 322), mark247, mark322, template374, [
       (EN.Certificate.SharedKeys.v46919, maskMove655), (EN.Certificate.SharedKeys.v47067,
       maskMove1254)]⟩,
     ⟨(blockIndex 247), (blockIndex 325), mark247, mark325, template374, [
       (EN.Certificate.SharedKeys.v46920, maskMove655), (EN.Certificate.SharedKeys.v47077,
       maskMove1254)]⟩,
     ⟨(blockIndex 247), (blockIndex 326), mark247, mark326, template374, [
       (EN.Certificate.SharedKeys.v46921, maskMove655), (EN.Certificate.SharedKeys.v47083,
       maskMove1252)]⟩,
     ⟨(blockIndex 247), (blockIndex 327), mark247, mark327, template375, [
       (EN.Certificate.SharedKeys.v46986, maskMove663), (EN.Certificate.SharedKeys.v47125,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 329), mark247, mark329, template375, [
       (EN.Certificate.SharedKeys.v46998, maskMove663), (EN.Certificate.SharedKeys.v47137,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 330), mark247, mark330, template375, [
       (EN.Certificate.SharedKeys.v47006, maskMove663), (EN.Certificate.SharedKeys.v47144,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 331), mark247, mark331, template375, [
       (EN.Certificate.SharedKeys.v46964, maskMove663), (EN.Certificate.SharedKeys.v47105,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 332), mark247, mark332, template375, [
       (EN.Certificate.SharedKeys.v47012, maskMove663), (EN.Certificate.SharedKeys.v47148,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 333), mark247, mark333, template375, [
       (EN.Certificate.SharedKeys.v47013, maskMove663), (EN.Certificate.SharedKeys.v47149,
       maskMove1258)]⟩,
     ⟨(blockIndex 247), (blockIndex 334), mark247, mark334, template375, [
       (EN.Certificate.SharedKeys.v47007, maskMove663), (EN.Certificate.SharedKeys.v47129,
       maskMove1260)]⟩,
     ⟨(blockIndex 247), (blockIndex 337), mark247, mark337, template375, [
       (EN.Certificate.SharedKeys.v47008, maskMove663), (EN.Certificate.SharedKeys.v47139,
       maskMove1260)]⟩,
     ⟨(blockIndex 247), (blockIndex 338), mark247, mark338, template375, [
       (EN.Certificate.SharedKeys.v47009, maskMove663), (EN.Certificate.SharedKeys.v47145,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 248), mark248, mark248, template371, [
       (EN.Certificate.SharedKeys.v43037, maskMove580), (EN.Certificate.SharedKeys.v46333,
       maskMove1165)]⟩,
     ⟨(blockIndex 248), (blockIndex 249), mark248, mark249, template371, [
       (EN.Certificate.SharedKeys.v43039, maskMove580), (EN.Certificate.SharedKeys.v46342,
       maskMove1165)]⟩,
     ⟨(blockIndex 248), (blockIndex 250), mark248, mark250, template371, [
       (EN.Certificate.SharedKeys.v43042, maskMove580), (EN.Certificate.SharedKeys.v46343,
       maskMove1165)]⟩,
     ⟨(blockIndex 248), (blockIndex 251), mark248, mark251, template371, [
       (EN.Certificate.SharedKeys.v43041, maskMove580), (EN.Certificate.SharedKeys.v46340,
       maskMove1165)]⟩,
     ⟨(blockIndex 248), (blockIndex 254), mark248, mark254, template371, [
       (EN.Certificate.SharedKeys.v43044, maskMove580), (EN.Certificate.SharedKeys.v46341,
       maskMove1165)]⟩,
     ⟨(blockIndex 248), (blockIndex 288), mark248, mark288, template372, [
       (EN.Certificate.SharedKeys.v46509, maskMove609), (EN.Certificate.SharedKeys.v46781,
       maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 289), mark248, mark289, template372, [
       (EN.Certificate.SharedKeys.v46521, maskMove609), (EN.Certificate.SharedKeys.v46794,
       maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 290), mark248, mark290, template372, [
       (EN.Certificate.SharedKeys.v46520, maskMove609), (EN.Certificate.SharedKeys.v46793,
       maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 291), mark248, mark291, template372, [
       (EN.Certificate.SharedKeys.v46517, maskMove609), (EN.Certificate.SharedKeys.v46790,
       maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 292), mark248, mark292, template372, [
       (EN.Certificate.SharedKeys.v46522, maskMove609), (EN.Certificate.SharedKeys.v46795,
       maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 293), mark248, mark293, template372, [
       (EN.Certificate.SharedKeys.v46518, maskMove609), (EN.Certificate.SharedKeys.v46791,
       maskMove1201)]⟩] (by checked_rfl)

end Representatives11136

namespace Representatives11168


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 248), (blockIndex 294), mark248, mark294, template372, [
      (EN.Certificate.SharedKeys.v46519, maskMove609), (EN.Certificate.SharedKeys.v46792,
      maskMove1201)]⟩,
     ⟨(blockIndex 248), (blockIndex 316), mark248, mark316, template374, [
       (EN.Certificate.SharedKeys.v46885, maskMove655), (EN.Certificate.SharedKeys.v47049,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 318), mark248, mark318, template374, [
       (EN.Certificate.SharedKeys.v46886, maskMove655), (EN.Certificate.SharedKeys.v47050,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 319), mark248, mark319, template374, [
       (EN.Certificate.SharedKeys.v46887, maskMove655), (EN.Certificate.SharedKeys.v47051,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 320), mark248, mark320, template374, [
       (EN.Certificate.SharedKeys.v46893, maskMove655), (EN.Certificate.SharedKeys.v47058,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 321), mark248, mark321, template374, [
       (EN.Certificate.SharedKeys.v46894, maskMove655), (EN.Certificate.SharedKeys.v47059,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 322), mark248, mark322, template374, [
       (EN.Certificate.SharedKeys.v46888, maskMove655), (EN.Certificate.SharedKeys.v47053,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 325), mark248, mark325, template374, [
       (EN.Certificate.SharedKeys.v46889, maskMove655), (EN.Certificate.SharedKeys.v47054,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 326), mark248, mark326, template374, [
       (EN.Certificate.SharedKeys.v46890, maskMove655), (EN.Certificate.SharedKeys.v47055,
       maskMove1252)]⟩,
     ⟨(blockIndex 248), (blockIndex 327), mark248, mark327, template375, [
       (EN.Certificate.SharedKeys.v46973, maskMove663), (EN.Certificate.SharedKeys.v47111,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 329), mark248, mark329, template375, [
       (EN.Certificate.SharedKeys.v46974, maskMove663), (EN.Certificate.SharedKeys.v47112,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 330), mark248, mark330, template375, [
       (EN.Certificate.SharedKeys.v46975, maskMove663), (EN.Certificate.SharedKeys.v47113,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 331), mark248, mark331, template375, [
       (EN.Certificate.SharedKeys.v46961, maskMove663), (EN.Certificate.SharedKeys.v47102,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 332), mark248, mark332, template375, [
       (EN.Certificate.SharedKeys.v46981, maskMove663), (EN.Certificate.SharedKeys.v47120,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 333), mark248, mark333, template375, [
       (EN.Certificate.SharedKeys.v46982, maskMove663), (EN.Certificate.SharedKeys.v47121,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 334), mark248, mark334, template375, [
       (EN.Certificate.SharedKeys.v46976, maskMove663), (EN.Certificate.SharedKeys.v47115,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 337), mark248, mark337, template375, [
       (EN.Certificate.SharedKeys.v46977, maskMove663), (EN.Certificate.SharedKeys.v47116,
       maskMove1258)]⟩,
     ⟨(blockIndex 248), (blockIndex 338), mark248, mark338, template375, [
       (EN.Certificate.SharedKeys.v46978, maskMove663), (EN.Certificate.SharedKeys.v47117,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 249), mark249, mark249, template371, [
       (EN.Certificate.SharedKeys.v43050, maskMove580), (EN.Certificate.SharedKeys.v46351,
       maskMove1162)]⟩,
     ⟨(blockIndex 249), (blockIndex 250), mark249, mark250, template371, [
       (EN.Certificate.SharedKeys.v43052, maskMove580), (EN.Certificate.SharedKeys.v46353,
       maskMove1162)]⟩,
     ⟨(blockIndex 249), (blockIndex 251), mark249, mark251, template371, [
       (EN.Certificate.SharedKeys.v43051, maskMove581), (EN.Certificate.SharedKeys.v46352,
       maskMove1163)]⟩,
     ⟨(blockIndex 249), (blockIndex 254), mark249, mark254, template371, [
       (EN.Certificate.SharedKeys.v43053, maskMove581), (EN.Certificate.SharedKeys.v46355,
       maskMove1163)]⟩,
     ⟨(blockIndex 249), (blockIndex 289), mark249, mark289, template372, [
       (EN.Certificate.SharedKeys.v46570, maskMove608), (EN.Certificate.SharedKeys.v46852,
       maskMove1200)]⟩,
     ⟨(blockIndex 249), (blockIndex 290), mark249, mark290, template372, [
       (EN.Certificate.SharedKeys.v46571, maskMove609), (EN.Certificate.SharedKeys.v46853,
       maskMove1201)]⟩,
     ⟨(blockIndex 249), (blockIndex 291), mark249, mark291, template372, [
       (EN.Certificate.SharedKeys.v46555, maskMove608), (EN.Certificate.SharedKeys.v46837,
       maskMove1200)]⟩,
     ⟨(blockIndex 249), (blockIndex 292), mark249, mark292, template372, [
       (EN.Certificate.SharedKeys.v46572, maskMove608), (EN.Certificate.SharedKeys.v46854,
       maskMove1200)]⟩,
     ⟨(blockIndex 249), (blockIndex 293), mark249, mark293, template372, [
       (EN.Certificate.SharedKeys.v46562, maskMove608), (EN.Certificate.SharedKeys.v46844,
       maskMove1200)]⟩,
     ⟨(blockIndex 249), (blockIndex 294), mark249, mark294, template372, [
       (EN.Certificate.SharedKeys.v46567, maskMove608), (EN.Certificate.SharedKeys.v46849,
       maskMove1200)]⟩,
     ⟨(blockIndex 249), (blockIndex 316), mark249, mark316, template374, [
       (EN.Certificate.SharedKeys.v46906, maskMove655), (EN.Certificate.SharedKeys.v47071,
       maskMove1252)]⟩,
     ⟨(blockIndex 249), (blockIndex 318), mark249, mark318, template374, [
       (EN.Certificate.SharedKeys.v46916, maskMove655), (EN.Certificate.SharedKeys.v47080,
       maskMove1252)]⟩,
     ⟨(blockIndex 249), (blockIndex 319), mark249, mark319, template374, [
       (EN.Certificate.SharedKeys.v46924, maskMove655), (EN.Certificate.SharedKeys.v47086,
       maskMove1252)]⟩,
     ⟨(blockIndex 249), (blockIndex 320), mark249, mark320, template374, [
       (EN.Certificate.SharedKeys.v46956, maskMove655), (EN.Certificate.SharedKeys.v47097,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives11168

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11200


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 249), (blockIndex 321), mark249, mark321, template374, [
      (EN.Certificate.SharedKeys.v46957, maskMove655), (EN.Certificate.SharedKeys.v47098,
      maskMove1252)]⟩,
     ⟨(blockIndex 249), (blockIndex 322), mark249, mark322, template374, [
       (EN.Certificate.SharedKeys.v46933, maskMove655), (EN.Certificate.SharedKeys.v47071,
       maskMove1254)]⟩,
     ⟨(blockIndex 249), (blockIndex 325), mark249, mark325, template374, [
       (EN.Certificate.SharedKeys.v46940, maskMove655), (EN.Certificate.SharedKeys.v47080,
       maskMove1254)]⟩,
     ⟨(blockIndex 249), (blockIndex 326), mark249, mark326, template374, [
       (EN.Certificate.SharedKeys.v46945, maskMove655), (EN.Certificate.SharedKeys.v47086,
       maskMove1254)]⟩,
     ⟨(blockIndex 249), (blockIndex 327), mark249, mark327, template375, [
       (EN.Certificate.SharedKeys.v46994, maskMove663), (EN.Certificate.SharedKeys.v47133,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 329), mark249, mark329, template375, [
       (EN.Certificate.SharedKeys.v47004, maskMove663), (EN.Certificate.SharedKeys.v47142,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 330), mark249, mark330, template375, [
       (EN.Certificate.SharedKeys.v47012, maskMove663), (EN.Certificate.SharedKeys.v47148,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 331), mark249, mark331, template375, [
       (EN.Certificate.SharedKeys.v46970, maskMove663), (EN.Certificate.SharedKeys.v47108,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 332), mark249, mark332, template375, [
       (EN.Certificate.SharedKeys.v47044, maskMove663), (EN.Certificate.SharedKeys.v47159,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 333), mark249, mark333, template375, [
       (EN.Certificate.SharedKeys.v47045, maskMove663), (EN.Certificate.SharedKeys.v47160,
       maskMove1258)]⟩,
     ⟨(blockIndex 249), (blockIndex 334), mark249, mark334, template375, [
       (EN.Certificate.SharedKeys.v47021, maskMove663), (EN.Certificate.SharedKeys.v47133,
       maskMove1260)]⟩,
     ⟨(blockIndex 249), (blockIndex 337), mark249, mark337, template375, [
       (EN.Certificate.SharedKeys.v47028, maskMove663), (EN.Certificate.SharedKeys.v47142,
       maskMove1260)]⟩,
     ⟨(blockIndex 249), (blockIndex 338), mark249, mark338, template375, [
       (EN.Certificate.SharedKeys.v47033, maskMove663), (EN.Certificate.SharedKeys.v47148,
       maskMove1260)]⟩,
     ⟨(blockIndex 250), (blockIndex 250), mark250, mark250, template371, [
       (EN.Certificate.SharedKeys.v43062, maskMove580), (EN.Certificate.SharedKeys.v46361,
       maskMove1162)]⟩,
     ⟨(blockIndex 250), (blockIndex 251), mark250, mark251, template371, [
       (EN.Certificate.SharedKeys.v43056, maskMove581), (EN.Certificate.SharedKeys.v46358,
       maskMove1163)]⟩,
     ⟨(blockIndex 250), (blockIndex 252), mark250, mark252, template371, [
       (EN.Certificate.SharedKeys.v43063, maskMove580), (EN.Certificate.SharedKeys.v46362,
       maskMove1162)]⟩,
     ⟨(blockIndex 250), (blockIndex 253), mark250, mark253, template371, [
       (EN.Certificate.SharedKeys.v43059, maskMove582), (EN.Certificate.SharedKeys.v46360,
       maskMove1164)]⟩,
     ⟨(blockIndex 250), (blockIndex 254), mark250, mark254, template371, [
       (EN.Certificate.SharedKeys.v43064, maskMove581), (EN.Certificate.SharedKeys.v46363,
       maskMove1163)]⟩,
     ⟨(blockIndex 250), (blockIndex 289), mark250, mark289, template372, [
       (EN.Certificate.SharedKeys.v46571, maskMove609), (EN.Certificate.SharedKeys.v46853,
       maskMove1201)]⟩,
     ⟨(blockIndex 250), (blockIndex 291), mark250, mark291, template372, [
       (EN.Certificate.SharedKeys.v46556, maskMove608), (EN.Certificate.SharedKeys.v46838,
       maskMove1200)]⟩,
     ⟨(blockIndex 250), (blockIndex 292), mark250, mark292, template372, [
       (EN.Certificate.SharedKeys.v46572, maskMove609), (EN.Certificate.SharedKeys.v46854,
       maskMove1201)]⟩,
     ⟨(blockIndex 250), (blockIndex 293), mark250, mark293, template372, [
       (EN.Certificate.SharedKeys.v46563, maskMove608), (EN.Certificate.SharedKeys.v46845,
       maskMove1200)]⟩,
     ⟨(blockIndex 250), (blockIndex 294), mark250, mark294, template372, [
       (EN.Certificate.SharedKeys.v46568, maskMove608), (EN.Certificate.SharedKeys.v46850,
       maskMove1200)]⟩,
     ⟨(blockIndex 250), (blockIndex 311), mark250, mark311, template373, [
       (EN.Certificate.SharedKeys.v46573, maskMove650), (EN.Certificate.SharedKeys.v46855,
       maskMove1249)]⟩,
     ⟨(blockIndex 250), (blockIndex 313), mark250, mark313, template373, [
       (EN.Certificate.SharedKeys.v46557, maskMove649), (EN.Certificate.SharedKeys.v46839,
       maskMove1248)]⟩,
     ⟨(blockIndex 250), (blockIndex 314), mark250, mark314, template373, [
       (EN.Certificate.SharedKeys.v46564, maskMove649), (EN.Certificate.SharedKeys.v46846,
       maskMove1248)]⟩,
     ⟨(blockIndex 250), (blockIndex 315), mark250, mark315, template373, [
       (EN.Certificate.SharedKeys.v46569, maskMove649), (EN.Certificate.SharedKeys.v46851,
       maskMove1248)]⟩,
     ⟨(blockIndex 250), (blockIndex 316), mark250, mark316, template374, [
       (EN.Certificate.SharedKeys.v46907, maskMove655), (EN.Certificate.SharedKeys.v47072,
       maskMove1252)]⟩,
     ⟨(blockIndex 250), (blockIndex 317), mark250, mark317, template374, [
       (EN.Certificate.SharedKeys.v46908, maskMove656), (EN.Certificate.SharedKeys.v47073,
       maskMove1253)]⟩,
     ⟨(blockIndex 250), (blockIndex 318), mark250, mark318, template374, [
       (EN.Certificate.SharedKeys.v46917, maskMove655), (EN.Certificate.SharedKeys.v47081,
       maskMove1252)]⟩,
     ⟨(blockIndex 250), (blockIndex 319), mark250, mark319, template374, [
       (EN.Certificate.SharedKeys.v46925, maskMove655), (EN.Certificate.SharedKeys.v47087,
       maskMove1252)]⟩,
     ⟨(blockIndex 250), (blockIndex 320), mark250, mark320, template374, [
       (EN.Certificate.SharedKeys.v46957, maskMove655), (EN.Certificate.SharedKeys.v47098,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives11200

namespace Representatives11232


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 250), (blockIndex 321), mark250, mark321, template374, [
      (EN.Certificate.SharedKeys.v46958, maskMove655), (EN.Certificate.SharedKeys.v47099,
      maskMove1252)]⟩,
     ⟨(blockIndex 250), (blockIndex 322), mark250, mark322, template374, [
       (EN.Certificate.SharedKeys.v46934, maskMove655), (EN.Certificate.SharedKeys.v47072,
       maskMove1254)]⟩,
     ⟨(blockIndex 250), (blockIndex 323), mark250, mark323, template374, [
       (EN.Certificate.SharedKeys.v46959, maskMove655), (EN.Certificate.SharedKeys.v47100,
       maskMove1252)]⟩,
     ⟨(blockIndex 250), (blockIndex 324), mark250, mark324, template374, [
       (EN.Certificate.SharedKeys.v46935, maskMove656), (EN.Certificate.SharedKeys.v47073,
       maskMove1255)]⟩,
     ⟨(blockIndex 250), (blockIndex 325), mark250, mark325, template374, [
       (EN.Certificate.SharedKeys.v46941, maskMove655), (EN.Certificate.SharedKeys.v47081,
       maskMove1254)]⟩,
     ⟨(blockIndex 250), (blockIndex 326), mark250, mark326, template374, [
       (EN.Certificate.SharedKeys.v46946, maskMove655), (EN.Certificate.SharedKeys.v47087,
       maskMove1254)]⟩,
     ⟨(blockIndex 250), (blockIndex 327), mark250, mark327, template375, [
       (EN.Certificate.SharedKeys.v46995, maskMove663), (EN.Certificate.SharedKeys.v47134,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 328), mark250, mark328, template375, [
       (EN.Certificate.SharedKeys.v46996, maskMove664), (EN.Certificate.SharedKeys.v47135,
       maskMove1259)]⟩,
     ⟨(blockIndex 250), (blockIndex 329), mark250, mark329, template375, [
       (EN.Certificate.SharedKeys.v47005, maskMove663), (EN.Certificate.SharedKeys.v47143,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 330), mark250, mark330, template375, [
       (EN.Certificate.SharedKeys.v47013, maskMove663), (EN.Certificate.SharedKeys.v47149,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 331), mark250, mark331, template375, [
       (EN.Certificate.SharedKeys.v46971, maskMove663), (EN.Certificate.SharedKeys.v47109,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 332), mark250, mark332, template375, [
       (EN.Certificate.SharedKeys.v47045, maskMove663), (EN.Certificate.SharedKeys.v47160,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 333), mark250, mark333, template375, [
       (EN.Certificate.SharedKeys.v47046, maskMove663), (EN.Certificate.SharedKeys.v47161,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 334), mark250, mark334, template375, [
       (EN.Certificate.SharedKeys.v47022, maskMove663), (EN.Certificate.SharedKeys.v47134,
       maskMove1260)]⟩,
     ⟨(blockIndex 250), (blockIndex 335), mark250, mark335, template375, [
       (EN.Certificate.SharedKeys.v47047, maskMove663), (EN.Certificate.SharedKeys.v47162,
       maskMove1258)]⟩,
     ⟨(blockIndex 250), (blockIndex 336), mark250, mark336, template375, [
       (EN.Certificate.SharedKeys.v47023, maskMove664), (EN.Certificate.SharedKeys.v47135,
       maskMove1261)]⟩,
     ⟨(blockIndex 250), (blockIndex 337), mark250, mark337, template375, [
       (EN.Certificate.SharedKeys.v47029, maskMove663), (EN.Certificate.SharedKeys.v47143,
       maskMove1260)]⟩,
     ⟨(blockIndex 250), (blockIndex 338), mark250, mark338, template375, [
       (EN.Certificate.SharedKeys.v47034, maskMove663), (EN.Certificate.SharedKeys.v47149,
       maskMove1260)]⟩,
     ⟨(blockIndex 251), (blockIndex 251), mark251, mark251, template371, [
       (EN.Certificate.SharedKeys.v43055, maskMove580), (EN.Certificate.SharedKeys.v46357,
       maskMove1162)]⟩,
     ⟨(blockIndex 251), (blockIndex 253), mark251, mark253, template371, [
       (EN.Certificate.SharedKeys.v43058, maskMove580), (EN.Certificate.SharedKeys.v46359,
       maskMove1162)]⟩,
     ⟨(blockIndex 251), (blockIndex 254), mark251, mark254, template371, [
       (EN.Certificate.SharedKeys.v43061, maskMove580), (EN.Certificate.SharedKeys.v46360,
       maskMove1165)]⟩,
     ⟨(blockIndex 251), (blockIndex 291), mark251, mark291, template372, [
       (EN.Certificate.SharedKeys.v46552, maskMove609), (EN.Certificate.SharedKeys.v46834,
       maskMove1201)]⟩,
     ⟨(blockIndex 251), (blockIndex 293), mark251, mark293, template372, [
       (EN.Certificate.SharedKeys.v46553, maskMove609), (EN.Certificate.SharedKeys.v46835,
       maskMove1201)]⟩,
     ⟨(blockIndex 251), (blockIndex 294), mark251, mark294, template372, [
       (EN.Certificate.SharedKeys.v46554, maskMove609), (EN.Certificate.SharedKeys.v46836,
       maskMove1201)]⟩,
     ⟨(blockIndex 251), (blockIndex 314), mark251, mark314, template373, [
       (EN.Certificate.SharedKeys.v46560, maskMove650), (EN.Certificate.SharedKeys.v46842,
       maskMove1249)]⟩,
     ⟨(blockIndex 251), (blockIndex 315), mark251, mark315, template373, [
       (EN.Certificate.SharedKeys.v46561, maskMove650), (EN.Certificate.SharedKeys.v46843,
       maskMove1249)]⟩,
     ⟨(blockIndex 251), (blockIndex 316), mark251, mark316, template374, [
       (EN.Certificate.SharedKeys.v46903, maskMove655), (EN.Certificate.SharedKeys.v47068,
       maskMove1252)]⟩,
     ⟨(blockIndex 251), (blockIndex 317), mark251, mark317, template374, [
       (EN.Certificate.SharedKeys.v46904, maskMove656), (EN.Certificate.SharedKeys.v47069,
       maskMove1253)]⟩,
     ⟨(blockIndex 251), (blockIndex 318), mark251, mark318, template374, [
       (EN.Certificate.SharedKeys.v46914, maskMove655), (EN.Certificate.SharedKeys.v47078,
       maskMove1252)]⟩,
     ⟨(blockIndex 251), (blockIndex 319), mark251, mark319, template374, [
       (EN.Certificate.SharedKeys.v46922, maskMove655), (EN.Certificate.SharedKeys.v47084,
       maskMove1252)]⟩,
     ⟨(blockIndex 251), (blockIndex 320), mark251, mark320, template374, [
       (EN.Certificate.SharedKeys.v46950, maskMove655), (EN.Certificate.SharedKeys.v47091,
       maskMove1252)]⟩,
     ⟨(blockIndex 251), (blockIndex 321), mark251, mark321, template374, [
       (EN.Certificate.SharedKeys.v46951, maskMove655), (EN.Certificate.SharedKeys.v47092,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives11232

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11264


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 251), (blockIndex 322), mark251, mark322, template374, [
      (EN.Certificate.SharedKeys.v46930, maskMove655), (EN.Certificate.SharedKeys.v47068,
      maskMove1254)]⟩,
     ⟨(blockIndex 251), (blockIndex 323), mark251, mark323, template374, [
       (EN.Certificate.SharedKeys.v46952, maskMove655), (EN.Certificate.SharedKeys.v47093,
       maskMove1252)]⟩,
     ⟨(blockIndex 251), (blockIndex 324), mark251, mark324, template374, [
       (EN.Certificate.SharedKeys.v46931, maskMove656), (EN.Certificate.SharedKeys.v47069,
       maskMove1255)]⟩,
     ⟨(blockIndex 251), (blockIndex 325), mark251, mark325, template374, [
       (EN.Certificate.SharedKeys.v46938, maskMove655), (EN.Certificate.SharedKeys.v47078,
       maskMove1254)]⟩,
     ⟨(blockIndex 251), (blockIndex 326), mark251, mark326, template374, [
       (EN.Certificate.SharedKeys.v46943, maskMove655), (EN.Certificate.SharedKeys.v47084,
       maskMove1254)]⟩,
     ⟨(blockIndex 251), (blockIndex 327), mark251, mark327, template375, [
       (EN.Certificate.SharedKeys.v46991, maskMove663), (EN.Certificate.SharedKeys.v47130,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 328), mark251, mark328, template375, [
       (EN.Certificate.SharedKeys.v46992, maskMove664), (EN.Certificate.SharedKeys.v47131,
       maskMove1259)]⟩,
     ⟨(blockIndex 251), (blockIndex 329), mark251, mark329, template375, [
       (EN.Certificate.SharedKeys.v47002, maskMove663), (EN.Certificate.SharedKeys.v47140,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 330), mark251, mark330, template375, [
       (EN.Certificate.SharedKeys.v47010, maskMove663), (EN.Certificate.SharedKeys.v47146,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 331), mark251, mark331, template375, [
       (EN.Certificate.SharedKeys.v46968, maskMove663), (EN.Certificate.SharedKeys.v47106,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 332), mark251, mark332, template375, [
       (EN.Certificate.SharedKeys.v47038, maskMove663), (EN.Certificate.SharedKeys.v47153,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 333), mark251, mark333, template375, [
       (EN.Certificate.SharedKeys.v47039, maskMove663), (EN.Certificate.SharedKeys.v47154,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 334), mark251, mark334, template375, [
       (EN.Certificate.SharedKeys.v47018, maskMove663), (EN.Certificate.SharedKeys.v47130,
       maskMove1260)]⟩,
     ⟨(blockIndex 251), (blockIndex 335), mark251, mark335, template375, [
       (EN.Certificate.SharedKeys.v47040, maskMove663), (EN.Certificate.SharedKeys.v47155,
       maskMove1258)]⟩,
     ⟨(blockIndex 251), (blockIndex 336), mark251, mark336, template375, [
       (EN.Certificate.SharedKeys.v47019, maskMove664), (EN.Certificate.SharedKeys.v47131,
       maskMove1261)]⟩,
     ⟨(blockIndex 251), (blockIndex 337), mark251, mark337, template375, [
       (EN.Certificate.SharedKeys.v47026, maskMove663), (EN.Certificate.SharedKeys.v47140,
       maskMove1260)]⟩,
     ⟨(blockIndex 251), (blockIndex 338), mark251, mark338, template375, [
       (EN.Certificate.SharedKeys.v47031, maskMove663), (EN.Certificate.SharedKeys.v47146,
       maskMove1260)]⟩,
     ⟨(blockIndex 254), (blockIndex 254), mark254, mark254, template371, [
       (EN.Certificate.SharedKeys.v43066, maskMove580), (EN.Certificate.SharedKeys.v46362,
       maskMove1165)]⟩,
     ⟨(blockIndex 254), (blockIndex 294), mark254, mark294, template372, [
       (EN.Certificate.SharedKeys.v46566, maskMove609), (EN.Certificate.SharedKeys.v46848,
       maskMove1201)]⟩,
     ⟨(blockIndex 254), (blockIndex 316), mark254, mark316, template374, [
       (EN.Certificate.SharedKeys.v46905, maskMove655), (EN.Certificate.SharedKeys.v47070,
       maskMove1252)]⟩,
     ⟨(blockIndex 254), (blockIndex 318), mark254, mark318, template374, [
       (EN.Certificate.SharedKeys.v46915, maskMove655), (EN.Certificate.SharedKeys.v47079,
       maskMove1252)]⟩,
     ⟨(blockIndex 254), (blockIndex 319), mark254, mark319, template374, [
       (EN.Certificate.SharedKeys.v46923, maskMove655), (EN.Certificate.SharedKeys.v47085,
       maskMove1252)]⟩,
     ⟨(blockIndex 254), (blockIndex 320), mark254, mark320, template374, [
       (EN.Certificate.SharedKeys.v46954, maskMove655), (EN.Certificate.SharedKeys.v47095,
       maskMove1252)]⟩,
     ⟨(blockIndex 254), (blockIndex 321), mark254, mark321, template374, [
       (EN.Certificate.SharedKeys.v46955, maskMove655), (EN.Certificate.SharedKeys.v47096,
       maskMove1252)]⟩,
     ⟨(blockIndex 254), (blockIndex 322), mark254, mark322, template374, [
       (EN.Certificate.SharedKeys.v46932, maskMove655), (EN.Certificate.SharedKeys.v47070,
       maskMove1254)]⟩,
     ⟨(blockIndex 254), (blockIndex 325), mark254, mark325, template374, [
       (EN.Certificate.SharedKeys.v46939, maskMove655), (EN.Certificate.SharedKeys.v47079,
       maskMove1254)]⟩,
     ⟨(blockIndex 254), (blockIndex 326), mark254, mark326, template374, [
       (EN.Certificate.SharedKeys.v46944, maskMove655), (EN.Certificate.SharedKeys.v47085,
       maskMove1254)]⟩,
     ⟨(blockIndex 254), (blockIndex 327), mark254, mark327, template375, [
       (EN.Certificate.SharedKeys.v46993, maskMove663), (EN.Certificate.SharedKeys.v47132,
       maskMove1258)]⟩,
     ⟨(blockIndex 254), (blockIndex 329), mark254, mark329, template375, [
       (EN.Certificate.SharedKeys.v47003, maskMove663), (EN.Certificate.SharedKeys.v47141,
       maskMove1258)]⟩,
     ⟨(blockIndex 254), (blockIndex 330), mark254, mark330, template375, [
       (EN.Certificate.SharedKeys.v47011, maskMove663), (EN.Certificate.SharedKeys.v47147,
       maskMove1258)]⟩,
     ⟨(blockIndex 254), (blockIndex 331), mark254, mark331, template375, [
       (EN.Certificate.SharedKeys.v46969, maskMove663), (EN.Certificate.SharedKeys.v47107,
       maskMove1258)]⟩,
     ⟨(blockIndex 254), (blockIndex 332), mark254, mark332, template375, [
       (EN.Certificate.SharedKeys.v47042, maskMove663), (EN.Certificate.SharedKeys.v47157,
       maskMove1258)]⟩] (by checked_rfl)

end Representatives11264

namespace Representatives11296


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 254), (blockIndex 333), mark254, mark333, template375, [
      (EN.Certificate.SharedKeys.v47043, maskMove663), (EN.Certificate.SharedKeys.v47158,
      maskMove1258)]⟩,
     ⟨(blockIndex 254), (blockIndex 334), mark254, mark334, template375, [
       (EN.Certificate.SharedKeys.v47020, maskMove663), (EN.Certificate.SharedKeys.v47132,
       maskMove1260)]⟩,
     ⟨(blockIndex 254), (blockIndex 337), mark254, mark337, template375, [
       (EN.Certificate.SharedKeys.v47027, maskMove663), (EN.Certificate.SharedKeys.v47141,
       maskMove1260)]⟩,
     ⟨(blockIndex 254), (blockIndex 338), mark254, mark338, template375, [
       (EN.Certificate.SharedKeys.v47032, maskMove663), (EN.Certificate.SharedKeys.v47147,
       maskMove1260)]⟩,
     ⟨(blockIndex 316), (blockIndex 316), mark316, mark316, template376, [
       (EN.Certificate.SharedKeys.v43531, maskMove665), (EN.Certificate.SharedKeys.v47185,
       maskMove1262)]⟩,
     ⟨(blockIndex 316), (blockIndex 317), mark316, mark317, template376, [
       (EN.Certificate.SharedKeys.v43533, maskMove665), (EN.Certificate.SharedKeys.v47186,
       maskMove1262)]⟩,
     ⟨(blockIndex 316), (blockIndex 319), mark316, mark319, template376, [
       (EN.Certificate.SharedKeys.v43535, maskMove665), (EN.Certificate.SharedKeys.v47187,
       maskMove1262)]⟩,
     ⟨(blockIndex 316), (blockIndex 320), mark316, mark320, template376, [
       (EN.Certificate.SharedKeys.v43528, maskMove665), (EN.Certificate.SharedKeys.v47188,
       maskMove1262)]⟩,
     ⟨(blockIndex 316), (blockIndex 322), mark316, mark322, template376, [
       (EN.Certificate.SharedKeys.v43532, maskMove666), (EN.Certificate.SharedKeys.v47175,
       maskMove1263)]⟩,
     ⟨(blockIndex 316), (blockIndex 323), mark316, mark323, template376, [
       (EN.Certificate.SharedKeys.v43529, maskMove667), (EN.Certificate.SharedKeys.v47189,
       maskMove1262)]⟩,
     ⟨(blockIndex 316), (blockIndex 324), mark316, mark324, template376, [
       (EN.Certificate.SharedKeys.v43534, maskMove666), (EN.Certificate.SharedKeys.v47176,
       maskMove1264)]⟩,
     ⟨(blockIndex 316), (blockIndex 326), mark316, mark326, template376, [
       (EN.Certificate.SharedKeys.v43536, maskMove666), (EN.Certificate.SharedKeys.v47182,
       maskMove1263)]⟩,
     ⟨(blockIndex 316), (blockIndex 327), mark316, mark327, template377, [
       (EN.Certificate.SharedKeys.v47169, maskMove671), (EN.Certificate.SharedKeys.v47215,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 328), mark316, mark328, template377, [
       (EN.Certificate.SharedKeys.v47170, maskMove671), (EN.Certificate.SharedKeys.v47216,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 330), mark316, mark330, template377, [
       (EN.Certificate.SharedKeys.v47171, maskMove671), (EN.Certificate.SharedKeys.v47217,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 331), mark316, mark331, template377, [
       (EN.Certificate.SharedKeys.v47164, maskMove671), (EN.Certificate.SharedKeys.v47198,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 332), mark316, mark332, template377, [
       (EN.Certificate.SharedKeys.v47178, maskMove671), (EN.Certificate.SharedKeys.v47221,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 334), mark316, mark334, template377, [
       (EN.Certificate.SharedKeys.v47172, maskMove671), (EN.Certificate.SharedKeys.v47206,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 335), mark316, mark335, template377, [
       (EN.Certificate.SharedKeys.v47179, maskMove671), (EN.Certificate.SharedKeys.v47222,
       maskMove1266)]⟩,
     ⟨(blockIndex 316), (blockIndex 336), mark316, mark336, template377, [
       (EN.Certificate.SharedKeys.v47173, maskMove671), (EN.Certificate.SharedKeys.v47207,
       maskMove1267)]⟩,
     ⟨(blockIndex 316), (blockIndex 338), mark316, mark338, template377, [
       (EN.Certificate.SharedKeys.v47174, maskMove671), (EN.Certificate.SharedKeys.v47212,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 319), mark319, mark319, template376, [
       (EN.Certificate.SharedKeys.v43537, maskMove665), (EN.Certificate.SharedKeys.v47190,
       maskMove1262)]⟩,
     ⟨(blockIndex 319), (blockIndex 320), mark319, mark320, template376, [
       (EN.Certificate.SharedKeys.v43530, maskMove665), (EN.Certificate.SharedKeys.v47191,
       maskMove1262)]⟩,
     ⟨(blockIndex 319), (blockIndex 322), mark319, mark322, template376, [
       (EN.Certificate.SharedKeys.v43536, maskMove668), (EN.Certificate.SharedKeys.v47177,
       maskMove1263)]⟩,
     ⟨(blockIndex 319), (blockIndex 326), mark319, mark326, template376, [
       (EN.Certificate.SharedKeys.v43538, maskMove666), (EN.Certificate.SharedKeys.v47183,
       maskMove1263)]⟩,
     ⟨(blockIndex 319), (blockIndex 327), mark319, mark327, template377, [
       (EN.Certificate.SharedKeys.v47171, maskMove671), (EN.Certificate.SharedKeys.v47217,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 330), mark319, mark330, template377, [
       (EN.Certificate.SharedKeys.v47180, maskMove671), (EN.Certificate.SharedKeys.v47223,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 331), mark319, mark331, template377, [
       (EN.Certificate.SharedKeys.v47165, maskMove671), (EN.Certificate.SharedKeys.v47199,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 332), mark319, mark332, template377, [
       (EN.Certificate.SharedKeys.v47184, maskMove671), (EN.Certificate.SharedKeys.v47225,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 334), mark319, mark334, template377, [
       (EN.Certificate.SharedKeys.v47174, maskMove674), (EN.Certificate.SharedKeys.v47208,
       maskMove1266)]⟩,
     ⟨(blockIndex 319), (blockIndex 338), mark319, mark338, template377, [
       (EN.Certificate.SharedKeys.v47181, maskMove671), (EN.Certificate.SharedKeys.v47213,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 320), mark320, mark320, template376, [
       (EN.Certificate.SharedKeys.v43526, maskMove665), (EN.Certificate.SharedKeys.v47192,
       maskMove1262)]⟩] (by checked_rfl)

end Representatives11296

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives11328


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 320), (blockIndex 321), mark320, mark321, template376, [
      (EN.Certificate.SharedKeys.v43527, maskMove665), (EN.Certificate.SharedKeys.v47193,
      maskMove1262)]⟩,
     ⟨(blockIndex 320), (blockIndex 322), mark320, mark322, template376, [
       (EN.Certificate.SharedKeys.v43528, maskMove668), (EN.Certificate.SharedKeys.v47178,
       maskMove1263)]⟩,
     ⟨(blockIndex 320), (blockIndex 325), mark320, mark325, template376, [
       (EN.Certificate.SharedKeys.v43529, maskMove668), (EN.Certificate.SharedKeys.v47179,
       maskMove1265)]⟩,
     ⟨(blockIndex 320), (blockIndex 326), mark320, mark326, template376, [
       (EN.Certificate.SharedKeys.v43530, maskMove668), (EN.Certificate.SharedKeys.v47184,
       maskMove1263)]⟩,
     ⟨(blockIndex 320), (blockIndex 327), mark320, mark327, template377, [
       (EN.Certificate.SharedKeys.v47178, maskMove671), (EN.Certificate.SharedKeys.v47221,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 329), mark320, mark329, template377, [
       (EN.Certificate.SharedKeys.v47179, maskMove673), (EN.Certificate.SharedKeys.v47222,
       maskMove1268)]⟩,
     ⟨(blockIndex 320), (blockIndex 330), mark320, mark330, template377, [
       (EN.Certificate.SharedKeys.v47184, maskMove671), (EN.Certificate.SharedKeys.v47225,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 331), mark320, mark331, template377, [
       (EN.Certificate.SharedKeys.v47168, maskMove671), (EN.Certificate.SharedKeys.v47202,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 332), mark320, mark332, template377, [
       (EN.Certificate.SharedKeys.v47192, maskMove671), (EN.Certificate.SharedKeys.v47226,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 333), mark320, mark333, template377, [
       (EN.Certificate.SharedKeys.v47193, maskMove671), (EN.Certificate.SharedKeys.v47227,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 334), mark320, mark334, template377, [
       (EN.Certificate.SharedKeys.v47178, maskMove674), (EN.Certificate.SharedKeys.v47209,
       maskMove1266)]⟩,
     ⟨(blockIndex 320), (blockIndex 337), mark320, mark337, template377, [
       (EN.Certificate.SharedKeys.v47179, maskMove676), (EN.Certificate.SharedKeys.v47210,
       maskMove1268)]⟩,
     ⟨(blockIndex 320), (blockIndex 338), mark320, mark338, template377, [
       (EN.Certificate.SharedKeys.v47184, maskMove674), (EN.Certificate.SharedKeys.v47214,
       maskMove1266)]⟩,
     ⟨(blockIndex 322), (blockIndex 322), mark322, mark322, template376, [
       (EN.Certificate.SharedKeys.v43532, maskMove670), (EN.Certificate.SharedKeys.v47172,
       maskMove1262)]⟩,
     ⟨(blockIndex 322), (blockIndex 324), mark322, mark324, template376, [
       (EN.Certificate.SharedKeys.v43534, maskMove669), (EN.Certificate.SharedKeys.v47173,
       maskMove1262)]⟩,
     ⟨(blockIndex 322), (blockIndex 326), mark322, mark326, template376, [
       (EN.Certificate.SharedKeys.v43536, maskMove669), (EN.Certificate.SharedKeys.v47174,
       maskMove1262)]⟩,
     ⟨(blockIndex 322), (blockIndex 327), mark322, mark327, template377, [
       (EN.Certificate.SharedKeys.v47175, maskMove671), (EN.Certificate.SharedKeys.v47218,
       maskMove1266)]⟩,
     ⟨(blockIndex 322), (blockIndex 328), mark322, mark328, template377, [
       (EN.Certificate.SharedKeys.v47176, maskMove672), (EN.Certificate.SharedKeys.v47219,
       maskMove1267)]⟩,
     ⟨(blockIndex 322), (blockIndex 330), mark322, mark330, template377, [
       (EN.Certificate.SharedKeys.v47182, maskMove671), (EN.Certificate.SharedKeys.v47220,
       maskMove1269)]⟩,
     ⟨(blockIndex 322), (blockIndex 331), mark322, mark331, template377, [
       (EN.Certificate.SharedKeys.v47166, maskMove671), (EN.Certificate.SharedKeys.v47200,
       maskMove1266)]⟩,
     ⟨(blockIndex 322), (blockIndex 332), mark322, mark332, template377, [
       (EN.Certificate.SharedKeys.v47188, maskMove671), (EN.Certificate.SharedKeys.v47221,
       maskMove1269)]⟩,
     ⟨(blockIndex 322), (blockIndex 334), mark322, mark334, template377, [
       (EN.Certificate.SharedKeys.v47175, maskMove674), (EN.Certificate.SharedKeys.v47206,
       maskMove1269)]⟩,
     ⟨(blockIndex 322), (blockIndex 335), mark322, mark335, template377, [
       (EN.Certificate.SharedKeys.v47189, maskMove671), (EN.Certificate.SharedKeys.v47222,
       maskMove1269)]⟩,
     ⟨(blockIndex 322), (blockIndex 336), mark322, mark336, template377, [
       (EN.Certificate.SharedKeys.v47176, maskMove675), (EN.Certificate.SharedKeys.v47207,
       maskMove1270)]⟩,
     ⟨(blockIndex 322), (blockIndex 338), mark322, mark338, template377, [
       (EN.Certificate.SharedKeys.v47182, maskMove674), (EN.Certificate.SharedKeys.v47212,
       maskMove1269)]⟩,
     ⟨(blockIndex 326), (blockIndex 326), mark326, mark326, template376, [
       (EN.Certificate.SharedKeys.v43538, maskMove670), (EN.Certificate.SharedKeys.v47181,
       maskMove1262)]⟩,
     ⟨(blockIndex 326), (blockIndex 327), mark326, mark327, template377, [
       (EN.Certificate.SharedKeys.v47177, maskMove671), (EN.Certificate.SharedKeys.v47220,
       maskMove1266)]⟩,
     ⟨(blockIndex 326), (blockIndex 330), mark326, mark330, template377, [
       (EN.Certificate.SharedKeys.v47183, maskMove671), (EN.Certificate.SharedKeys.v47224,
       maskMove1266)]⟩,
     ⟨(blockIndex 326), (blockIndex 331), mark326, mark331, template377, [
       (EN.Certificate.SharedKeys.v47167, maskMove671), (EN.Certificate.SharedKeys.v47201,
       maskMove1266)]⟩,
     ⟨(blockIndex 326), (blockIndex 332), mark326, mark332, template377, [
       (EN.Certificate.SharedKeys.v47191, maskMove671), (EN.Certificate.SharedKeys.v47225,
       maskMove1269)]⟩,
     ⟨(blockIndex 326), (blockIndex 334), mark326, mark334, template377, [
       (EN.Certificate.SharedKeys.v47177, maskMove674), (EN.Certificate.SharedKeys.v47208,
       maskMove1269)]⟩,
     ⟨(blockIndex 326), (blockIndex 338), mark326, mark338, template377, [
       (EN.Certificate.SharedKeys.v47183, maskMove674), (EN.Certificate.SharedKeys.v47213,
       maskMove1269)]⟩] (by checked_rfl)

end Representatives11328

namespace Representatives11360


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 327), (blockIndex 327), mark327, mark327, template378, [
      (EN.Certificate.SharedKeys.v47203, maskMove677), (EN.Certificate.SharedKeys.v47235,
      maskMove1271)]⟩,
     ⟨(blockIndex 327), (blockIndex 328), mark327, mark328, template378, [
       (EN.Certificate.SharedKeys.v47204, maskMove677), (EN.Certificate.SharedKeys.v47236,
       maskMove1271)]⟩,
     ⟨(blockIndex 327), (blockIndex 330), mark327, mark330, template378, [
       (EN.Certificate.SharedKeys.v47205, maskMove677), (EN.Certificate.SharedKeys.v47237,
       maskMove1271)]⟩,
     ⟨(blockIndex 327), (blockIndex 331), mark327, mark331, template378, [
       (EN.Certificate.SharedKeys.v47196, maskMove678), (EN.Certificate.SharedKeys.v47230,
       maskMove1272)]⟩,
     ⟨(blockIndex 327), (blockIndex 332), mark327, mark332, template378, [
       (EN.Certificate.SharedKeys.v47209, maskMove677), (EN.Certificate.SharedKeys.v47241,
       maskMove1271)]⟩,
     ⟨(blockIndex 327), (blockIndex 334), mark327, mark334, template378, [
       (EN.Certificate.SharedKeys.v47206, maskMove678), (EN.Certificate.SharedKeys.v47238,
       maskMove1272)]⟩,
     ⟨(blockIndex 327), (blockIndex 335), mark327, mark335, template378, [
       (EN.Certificate.SharedKeys.v47210, maskMove677), (EN.Certificate.SharedKeys.v47242,
       maskMove1271)]⟩,
     ⟨(blockIndex 327), (blockIndex 336), mark327, mark336, template378, [
       (EN.Certificate.SharedKeys.v47207, maskMove678), (EN.Certificate.SharedKeys.v47239,
       maskMove1272)]⟩,
     ⟨(blockIndex 327), (blockIndex 338), mark327, mark338, template378, [
       (EN.Certificate.SharedKeys.v47208, maskMove678), (EN.Certificate.SharedKeys.v47240,
       maskMove1272)]⟩,
     ⟨(blockIndex 330), (blockIndex 330), mark330, mark330, template378, [
       (EN.Certificate.SharedKeys.v47211, maskMove677), (EN.Certificate.SharedKeys.v47243,
       maskMove1271)]⟩,
     ⟨(blockIndex 330), (blockIndex 331), mark330, mark331, template378, [
       (EN.Certificate.SharedKeys.v47197, maskMove678), (EN.Certificate.SharedKeys.v47231,
       maskMove1272)]⟩,
     ⟨(blockIndex 330), (blockIndex 332), mark330, mark332, template378, [
       (EN.Certificate.SharedKeys.v47214, maskMove677), (EN.Certificate.SharedKeys.v47245,
       maskMove1271)]⟩,
     ⟨(blockIndex 330), (blockIndex 334), mark330, mark334, template378, [
       (EN.Certificate.SharedKeys.v47212, maskMove678), (EN.Certificate.SharedKeys.v47240,
       maskMove1273)]⟩,
     ⟨(blockIndex 330), (blockIndex 338), mark330, mark338, template378, [
       (EN.Certificate.SharedKeys.v47213, maskMove678), (EN.Certificate.SharedKeys.v47244,
       maskMove1272)]⟩,
     ⟨(blockIndex 331), (blockIndex 331), mark331, mark331, template378, [
       (EN.Certificate.SharedKeys.v47195, maskMove677), (EN.Certificate.SharedKeys.v47229,
       maskMove1271)]⟩,
     ⟨(blockIndex 331), (blockIndex 332), mark331, mark332, template378, [
       (EN.Certificate.SharedKeys.v47202, maskMove677), (EN.Certificate.SharedKeys.v47234,
       maskMove1271)]⟩,
     ⟨(blockIndex 331), (blockIndex 334), mark331, mark334, template378, [
       (EN.Certificate.SharedKeys.v47200, maskMove677), (EN.Certificate.SharedKeys.v47232,
       maskMove1271)]⟩,
     ⟨(blockIndex 331), (blockIndex 338), mark331, mark338, template378, [
       (EN.Certificate.SharedKeys.v47201, maskMove677), (EN.Certificate.SharedKeys.v47233,
       maskMove1271)]⟩,
     ⟨(blockIndex 332), (blockIndex 332), mark332, mark332, template378, [
       (EN.Certificate.SharedKeys.v47226, maskMove677), (EN.Certificate.SharedKeys.v47246,
       maskMove1271)]⟩,
     ⟨(blockIndex 332), (blockIndex 333), mark332, mark333, template378, [
       (EN.Certificate.SharedKeys.v47227, maskMove677), (EN.Certificate.SharedKeys.v47247,
       maskMove1271)]⟩,
     ⟨(blockIndex 332), (blockIndex 334), mark332, mark334, template378, [
       (EN.Certificate.SharedKeys.v47221, maskMove678), (EN.Certificate.SharedKeys.v47241,
       maskMove1273)]⟩,
     ⟨(blockIndex 332), (blockIndex 337), mark332, mark337, template378, [
       (EN.Certificate.SharedKeys.v47222, maskMove679), (EN.Certificate.SharedKeys.v47242,
       maskMove1274)]⟩,
     ⟨(blockIndex 332), (blockIndex 338), mark332, mark338, template378, [
       (EN.Certificate.SharedKeys.v47225, maskMove678), (EN.Certificate.SharedKeys.v47245,
       maskMove1273)]⟩,
     ⟨(blockIndex 334), (blockIndex 334), mark334, mark334, template378, [
       (EN.Certificate.SharedKeys.v47218, maskMove677), (EN.Certificate.SharedKeys.v47238,
       maskMove1276)]⟩,
     ⟨(blockIndex 334), (blockIndex 336), mark334, mark336, template378, [
       (EN.Certificate.SharedKeys.v47219, maskMove677), (EN.Certificate.SharedKeys.v47239,
       maskMove1277)]⟩,
     ⟨(blockIndex 334), (blockIndex 338), mark334, mark338, template378, [
       (EN.Certificate.SharedKeys.v47220, maskMove677), (EN.Certificate.SharedKeys.v47240,
       maskMove1275)]⟩,
     ⟨(blockIndex 338), (blockIndex 338), mark338, mark338, template378, [
       (EN.Certificate.SharedKeys.v47224, maskMove677), (EN.Certificate.SharedKeys.v47244,
       maskMove1276)]⟩] (by checked_rfl)

end Representatives11360

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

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
    [⟨(blockIndex 15), (blockIndex 83), mark15, mark83, template73, [
      (EN.Certificate.SharedKeys.v17904, maskMove173), (EN.Certificate.SharedKeys.v23121,
      maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 84), mark15, mark84, template73, [
       (EN.Certificate.SharedKeys.v17910, maskMove171), (EN.Certificate.SharedKeys.v23149,
       maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 85), mark15, mark85, template73, [
       (EN.Certificate.SharedKeys.v17911, maskMove171), (EN.Certificate.SharedKeys.v23150,
       maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 86), mark15, mark86, template73, [
       (EN.Certificate.SharedKeys.v17911, maskMove173), (EN.Certificate.SharedKeys.v23147,
       maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 151), mark15, mark151, template76, [
       (EN.Certificate.SharedKeys.v21595, maskMove233), (EN.Certificate.SharedKeys.v23423,
       maskMove754)]⟩,
     ⟨(blockIndex 15), (blockIndex 154), mark15, mark154, template76, [
       (EN.Certificate.SharedKeys.v21601, maskMove232), (EN.Certificate.SharedKeys.v23431,
       maskMove754)]⟩,
     ⟨(blockIndex 15), (blockIndex 155), mark15, mark155, template76, [
       (EN.Certificate.SharedKeys.v21602, maskMove233), (EN.Certificate.SharedKeys.v23434,
       maskMove754)]⟩,
     ⟨(blockIndex 15), (blockIndex 157), mark15, mark157, template76, [
       (EN.Certificate.SharedKeys.v21603, maskMove233), (EN.Certificate.SharedKeys.v23432,
       maskMove754)]⟩,
     ⟨(blockIndex 15), (blockIndex 161), mark15, mark161, template77, [
       (EN.Certificate.SharedKeys.v21612, maskMove236), (EN.Certificate.SharedKeys.v23457,
       maskMove756)]⟩,
     ⟨(blockIndex 15), (blockIndex 164), mark15, mark164, template77, [
       (EN.Certificate.SharedKeys.v21616, maskMove235), (EN.Certificate.SharedKeys.v23465,
       maskMove756)]⟩,
     ⟨(blockIndex 15), (blockIndex 165), mark15, mark165, template77, [
       (EN.Certificate.SharedKeys.v21612, maskMove242), (EN.Certificate.SharedKeys.v23450,
       maskMove756)]⟩,
     ⟨(blockIndex 15), (blockIndex 166), mark15, mark166, template77, [
       (EN.Certificate.SharedKeys.v21617, maskMove236), (EN.Certificate.SharedKeys.v23468,
       maskMove756)]⟩,
     ⟨(blockIndex 15), (blockIndex 168), mark15, mark168, template77, [
       (EN.Certificate.SharedKeys.v21617, maskMove239), (EN.Certificate.SharedKeys.v23466,
       maskMove756)]⟩,
     ⟨(blockIndex 15), (blockIndex 172), mark15, mark172, template78, [
       (EN.Certificate.SharedKeys.v04653, maskMove7)]⟩,
     ⟨(blockIndex 15), (blockIndex 173), mark15, mark173, template79, [
       (EN.Certificate.SharedKeys.v21674, maskMove284), (EN.Certificate.SharedKeys.v23576,
       maskMove818)]⟩,
     ⟨(blockIndex 15), (blockIndex 178), mark15, mark178, template78, [
       (EN.Certificate.SharedKeys.v04675, maskMove7)]⟩,
     ⟨(blockIndex 15), (blockIndex 179), mark15, mark179, template79, [
       (EN.Certificate.SharedKeys.v21669, maskMove284), (EN.Certificate.SharedKeys.v23581,
       maskMove817)]⟩,
     ⟨(blockIndex 15), (blockIndex 180), mark15, mark180, template78, [
       (EN.Certificate.SharedKeys.v04679, maskMove7)]⟩,
     ⟨(blockIndex 15), (blockIndex 181), mark15, mark181, template79, [
       (EN.Certificate.SharedKeys.v21680, maskMove284), (EN.Certificate.SharedKeys.v23584,
       maskMove818)]⟩,
     ⟨(blockIndex 15), (blockIndex 186), mark15, mark186, template79, [
       (EN.Certificate.SharedKeys.v21679, maskMove284), (EN.Certificate.SharedKeys.v23583,
       maskMove818)]⟩,
     ⟨(blockIndex 15), (blockIndex 187), mark15, mark187, template80, [
       (EN.Certificate.SharedKeys.v21741, maskMove286), (EN.Certificate.SharedKeys.v23597,
       maskMove821)]⟩,
     ⟨(blockIndex 15), (blockIndex 190), mark15, mark190, template80, [
       (EN.Certificate.SharedKeys.v21736, maskMove286), (EN.Certificate.SharedKeys.v23602,
       maskMove820)]⟩,
     ⟨(blockIndex 15), (blockIndex 191), mark15, mark191, template80, [
       (EN.Certificate.SharedKeys.v21736, maskMove287), (EN.Certificate.SharedKeys.v23592,
       maskMove821)]⟩,
     ⟨(blockIndex 15), (blockIndex 192), mark15, mark192, template80, [
       (EN.Certificate.SharedKeys.v21747, maskMove286), (EN.Certificate.SharedKeys.v23605,
       maskMove821)]⟩,
     ⟨(blockIndex 15), (blockIndex 195), mark15, mark195, template80, [
       (EN.Certificate.SharedKeys.v21746, maskMove286), (EN.Certificate.SharedKeys.v23604,
       maskMove821)]⟩,
     ⟨(blockIndex 15), (blockIndex 196), mark15, mark196, template81, [
       (EN.Certificate.SharedKeys.v22399, maskMove299), (EN.Certificate.SharedKeys.v23839,
       maskMove833)]⟩,
     ⟨(blockIndex 15), (blockIndex 197), mark15, mark197, template81, [
       (EN.Certificate.SharedKeys.v22407, maskMove299), (EN.Certificate.SharedKeys.v23846,
       maskMove833)]⟩,
     ⟨(blockIndex 15), (blockIndex 199), mark15, mark199, template81, [
       (EN.Certificate.SharedKeys.v22414, maskMove299), (EN.Certificate.SharedKeys.v23853,
       maskMove832)]⟩,
     ⟨(blockIndex 15), (blockIndex 200), mark15, mark200, template81, [
       (EN.Certificate.SharedKeys.v22422, maskMove299), (EN.Certificate.SharedKeys.v23857,
       maskMove833)]⟩,
     ⟨(blockIndex 15), (blockIndex 202), mark15, mark202, template81, [
       (EN.Certificate.SharedKeys.v22420, maskMove299), (EN.Certificate.SharedKeys.v23854,
       maskMove833)]⟩,
     ⟨(blockIndex 15), (blockIndex 203), mark15, mark203, template81, [
       (EN.Certificate.SharedKeys.v22423, maskMove299), (EN.Certificate.SharedKeys.v23858,
       maskMove833)]⟩,
     ⟨(blockIndex 15), (blockIndex 204), mark15, mark204, template81, [
       (EN.Certificate.SharedKeys.v22421, maskMove299), (EN.Certificate.SharedKeys.v23856,
       maskMove833)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 205), mark15, mark205, template82, [
      (EN.Certificate.SharedKeys.v22447, maskMove301), (EN.Certificate.SharedKeys.v23881,
      maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 206), mark15, mark206, template82, [
       (EN.Certificate.SharedKeys.v22455, maskMove301), (EN.Certificate.SharedKeys.v23888,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 208), mark15, mark208, template82, [
       (EN.Certificate.SharedKeys.v22462, maskMove301), (EN.Certificate.SharedKeys.v23895,
       maskMove835)]⟩,
     ⟨(blockIndex 15), (blockIndex 209), mark15, mark209, template82, [
       (EN.Certificate.SharedKeys.v22439, maskMove301), (EN.Certificate.SharedKeys.v23874,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 210), mark15, mark210, template82, [
       (EN.Certificate.SharedKeys.v22470, maskMove301), (EN.Certificate.SharedKeys.v23899,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 212), mark15, mark212, template82, [
       (EN.Certificate.SharedKeys.v22468, maskMove301), (EN.Certificate.SharedKeys.v23896,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 213), mark15, mark213, template82, [
       (EN.Certificate.SharedKeys.v22471, maskMove301), (EN.Certificate.SharedKeys.v23900,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 214), mark15, mark214, template82, [
       (EN.Certificate.SharedKeys.v22469, maskMove301), (EN.Certificate.SharedKeys.v23898,
       maskMove836)]⟩,
     ⟨(blockIndex 15), (blockIndex 234), mark15, mark234, template85, [
       (EN.Certificate.SharedKeys.v23080, maskMove342), (EN.Certificate.SharedKeys.v24019,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 236), mark15, mark236, template85, [
       (EN.Certificate.SharedKeys.v23089, maskMove342), (EN.Certificate.SharedKeys.v24027,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 237), mark15, mark237, template85, [
       (EN.Certificate.SharedKeys.v23095, maskMove342), (EN.Certificate.SharedKeys.v24033,
       maskMove866)]⟩,
     ⟨(blockIndex 15), (blockIndex 238), mark15, mark238, template85, [
       (EN.Certificate.SharedKeys.v23103, maskMove342), (EN.Certificate.SharedKeys.v24037,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 239), mark15, mark239, template85, [
       (EN.Certificate.SharedKeys.v23104, maskMove342), (EN.Certificate.SharedKeys.v24038,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 240), mark15, mark240, template85, [
       (EN.Certificate.SharedKeys.v23101, maskMove342), (EN.Certificate.SharedKeys.v24034,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 243), mark15, mark243, template85, [
       (EN.Certificate.SharedKeys.v23102, maskMove342), (EN.Certificate.SharedKeys.v24036,
       maskMove867)]⟩,
     ⟨(blockIndex 15), (blockIndex 244), mark15, mark244, template86, [
       (EN.Certificate.SharedKeys.v23131, maskMove343), (EN.Certificate.SharedKeys.v24064,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 246), mark15, mark246, template86, [
       (EN.Certificate.SharedKeys.v23140, maskMove343), (EN.Certificate.SharedKeys.v24072,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 247), mark15, mark247, template86, [
       (EN.Certificate.SharedKeys.v23146, maskMove343), (EN.Certificate.SharedKeys.v24078,
       maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 248), mark15, mark248, template86, [
       (EN.Certificate.SharedKeys.v23122, maskMove343), (EN.Certificate.SharedKeys.v24056,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 249), mark15, mark249, template86, [
       (EN.Certificate.SharedKeys.v23154, maskMove343), (EN.Certificate.SharedKeys.v24082,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 250), mark15, mark250, template86, [
       (EN.Certificate.SharedKeys.v23155, maskMove343), (EN.Certificate.SharedKeys.v24083,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 251), mark15, mark251, template86, [
       (EN.Certificate.SharedKeys.v23152, maskMove343), (EN.Certificate.SharedKeys.v24079,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 254), mark15, mark254, template86, [
       (EN.Certificate.SharedKeys.v23153, maskMove343), (EN.Certificate.SharedKeys.v24081,
       maskMove869)]⟩,
     ⟨(blockIndex 15), (blockIndex 316), mark15, mark316, template89, [
       (EN.Certificate.SharedKeys.v23424, maskMove468), (EN.Certificate.SharedKeys.v24100,
       maskMove988)]⟩,
     ⟨(blockIndex 15), (blockIndex 319), mark15, mark319, template89, [
       (EN.Certificate.SharedKeys.v23431, maskMove468), (EN.Certificate.SharedKeys.v24107,
       maskMove987)]⟩,
     ⟨(blockIndex 15), (blockIndex 320), mark15, mark320, template89, [
       (EN.Certificate.SharedKeys.v23438, maskMove468), (EN.Certificate.SharedKeys.v24110,
       maskMove988)]⟩,
     ⟨(blockIndex 15), (blockIndex 322), mark15, mark322, template89, [
       (EN.Certificate.SharedKeys.v23436, maskMove468), (EN.Certificate.SharedKeys.v24103,
       maskMove991)]⟩,
     ⟨(blockIndex 15), (blockIndex 326), mark15, mark326, template89, [
       (EN.Certificate.SharedKeys.v23437, maskMove468), (EN.Certificate.SharedKeys.v24109,
       maskMove988)]⟩,
     ⟨(blockIndex 15), (blockIndex 327), mark15, mark327, template90, [
       (EN.Certificate.SharedKeys.v23458, maskMove470), (EN.Certificate.SharedKeys.v24119,
       maskMove994)]⟩,
     ⟨(blockIndex 15), (blockIndex 330), mark15, mark330, template90, [
       (EN.Certificate.SharedKeys.v23465, maskMove470), (EN.Certificate.SharedKeys.v24126,
       maskMove993)]⟩,
     ⟨(blockIndex 15), (blockIndex 331), mark15, mark331, template90, [
       (EN.Certificate.SharedKeys.v23451, maskMove470), (EN.Certificate.SharedKeys.v24115,
       maskMove994)]⟩,
     ⟨(blockIndex 15), (blockIndex 332), mark15, mark332, template90, [
       (EN.Certificate.SharedKeys.v23472, maskMove470), (EN.Certificate.SharedKeys.v24129,
       maskMove994)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end
