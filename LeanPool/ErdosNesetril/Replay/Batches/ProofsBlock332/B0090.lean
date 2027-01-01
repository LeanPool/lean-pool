/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block332.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Replay.Keys.P050

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0090 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9120


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 68), mark52, mark68, template243, [
      (EN.Certificate.SharedKeys.v18420, maskMove145), (EN.Certificate.SharedKeys.v22804,
      maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), mark52, mark69, template244, [
       (EN.Certificate.SharedKeys.v18573, maskMove148), (EN.Certificate.SharedKeys.v22850,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), mark52, mark70, template244, [
       (EN.Certificate.SharedKeys.v18564, maskMove148), (EN.Certificate.SharedKeys.v22859,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 71), mark52, mark71, template244, [
       (EN.Certificate.SharedKeys.v18588, maskMove148), (EN.Certificate.SharedKeys.v22866,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), mark52, mark72, template244, [
       (EN.Certificate.SharedKeys.v18594, maskMove148), (EN.Certificate.SharedKeys.v22871,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 73), mark52, mark73, template244, [
       (EN.Certificate.SharedKeys.v18581, maskMove148), (EN.Certificate.SharedKeys.v22860,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 74), mark52, mark74, template244, [
       (EN.Certificate.SharedKeys.v18599, maskMove148), (EN.Certificate.SharedKeys.v22876,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 75), mark52, mark75, template244, [
       (EN.Certificate.SharedKeys.v18608, maskMove148), (EN.Certificate.SharedKeys.v22880,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 76), mark52, mark76, template244, [
       (EN.Certificate.SharedKeys.v18607, maskMove148), (EN.Certificate.SharedKeys.v22877,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), mark52, mark77, template244, [
       (EN.Certificate.SharedKeys.v18603, maskMove148), (EN.Certificate.SharedKeys.v22882,
       maskMove890)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), mark52, mark90, template245, [
       (EN.Certificate.SharedKeys.v17962, maskMove175), (EN.Certificate.SharedKeys.v25692,
       maskMove918)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), mark52, mark91, template247, [
       (EN.Certificate.SharedKeys.v18176, maskMove177), (EN.Certificate.SharedKeys.v25711,
       maskMove920)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), mark52, mark92, template247, [
       (EN.Certificate.SharedKeys.v18161, maskMove177), (EN.Certificate.SharedKeys.v25701,
       maskMove921)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), mark52, mark93, template247, [
       (EN.Certificate.SharedKeys.v18169, maskMove177), (EN.Certificate.SharedKeys.v25709,
       maskMove921)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), mark52, mark94, template247, [
       (EN.Certificate.SharedKeys.v18187, maskMove177), (EN.Certificate.SharedKeys.v25715,
       maskMove921)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), mark52, mark95, template247, [
       (EN.Certificate.SharedKeys.v18182, maskMove177), (EN.Certificate.SharedKeys.v25703,
       maskMove920)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), mark52, mark96, template247, [
       (EN.Certificate.SharedKeys.v18191, maskMove177), (EN.Certificate.SharedKeys.v25718,
       maskMove921)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), mark52, mark97, template247, [
       (EN.Certificate.SharedKeys.v18195, maskMove177), (EN.Certificate.SharedKeys.v25724,
       maskMove921)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), mark52, mark98, template247, [
       (EN.Certificate.SharedKeys.v18196, maskMove177), (EN.Certificate.SharedKeys.v25720,
       maskMove920)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), mark52, mark99, template248, [
       (EN.Certificate.SharedKeys.v21871, maskMove180), (EN.Certificate.SharedKeys.v26170,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 100), mark52, mark100, template248, [
       (EN.Certificate.SharedKeys.v21863, maskMove180), (EN.Certificate.SharedKeys.v26179,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), mark52, mark101, template248, [
       (EN.Certificate.SharedKeys.v21878, maskMove180), (EN.Certificate.SharedKeys.v26187,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), mark52, mark102, template248, [
       (EN.Certificate.SharedKeys.v21884, maskMove180), (EN.Certificate.SharedKeys.v26194,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), mark52, mark103, template248, [
       (EN.Certificate.SharedKeys.v21889, maskMove180), (EN.Certificate.SharedKeys.v26212,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), mark52, mark104, template248, [
       (EN.Certificate.SharedKeys.v21894, maskMove180), (EN.Certificate.SharedKeys.v26214,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), mark52, mark105, template248, [
       (EN.Certificate.SharedKeys.v21895, maskMove180), (EN.Certificate.SharedKeys.v26200,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), mark52, mark106, template248, [
       (EN.Certificate.SharedKeys.v21896, maskMove180), (EN.Certificate.SharedKeys.v26209,
       maskMove931)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), mark52, mark107, template249, [
       (EN.Certificate.SharedKeys.v22001, maskMove182), (EN.Certificate.SharedKeys.v26236,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), mark52, mark108, template249, [
       (EN.Certificate.SharedKeys.v21994, maskMove182), (EN.Certificate.SharedKeys.v26245,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), mark52, mark109, template249, [
       (EN.Certificate.SharedKeys.v22008, maskMove182), (EN.Certificate.SharedKeys.v26253,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), mark52, mark110, template249, [
       (EN.Certificate.SharedKeys.v22014, maskMove182), (EN.Certificate.SharedKeys.v26260,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), mark52, mark111, template249, [
       (EN.Certificate.SharedKeys.v22008, maskMove183), (EN.Certificate.SharedKeys.v26226,
       maskMove933)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9120
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9152


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 112), mark52, mark112, template249, [
      (EN.Certificate.SharedKeys.v22018, maskMove182), (EN.Certificate.SharedKeys.v26278,
      maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 113), mark52, mark113, template249, [
       (EN.Certificate.SharedKeys.v22022, maskMove182), (EN.Certificate.SharedKeys.v26280,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 114), mark52, mark114, template249, [
       (EN.Certificate.SharedKeys.v22022, maskMove183), (EN.Certificate.SharedKeys.v26266,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), mark52, mark115, template249, [
       (EN.Certificate.SharedKeys.v22023, maskMove182), (EN.Certificate.SharedKeys.v26275,
       maskMove933)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), mark52, mark116, template250, [
       (EN.Certificate.SharedKeys.v18493, maskMove234), (EN.Certificate.SharedKeys.v25888,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), mark52, mark117, template250, [
       (EN.Certificate.SharedKeys.v18470, maskMove234), (EN.Certificate.SharedKeys.v25871,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), mark52, mark118, template250, [
       (EN.Certificate.SharedKeys.v18492, maskMove234), (EN.Certificate.SharedKeys.v25880,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 119), mark52, mark119, template250, [
       (EN.Certificate.SharedKeys.v18494, maskMove234), (EN.Certificate.SharedKeys.v25895,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 120), mark52, mark120, template250, [
       (EN.Certificate.SharedKeys.v18478, maskMove234), (EN.Certificate.SharedKeys.v25906,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 121), mark52, mark121, template250, [
       (EN.Certificate.SharedKeys.v18495, maskMove234), (EN.Certificate.SharedKeys.v25913,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), mark52, mark122, template250, [
       (EN.Certificate.SharedKeys.v18485, maskMove234), (EN.Certificate.SharedKeys.v25901,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), mark52, mark123, template250, [
       (EN.Certificate.SharedKeys.v18496, maskMove234), (EN.Certificate.SharedKeys.v25911,
       maskMove979)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), mark52, mark124, template251, [
       (EN.Certificate.SharedKeys.v18904, maskMove236), (EN.Certificate.SharedKeys.v25938,
       maskMove981)]⟩,
     ⟨(blockIndex 52), (blockIndex 125), mark52, mark125, template251, [
       (EN.Certificate.SharedKeys.v18891, maskMove236), (EN.Certificate.SharedKeys.v25927,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), mark52, mark126, template251, [
       (EN.Certificate.SharedKeys.v18897, maskMove236), (EN.Certificate.SharedKeys.v25936,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), mark52, mark127, template251, [
       (EN.Certificate.SharedKeys.v18909, maskMove236), (EN.Certificate.SharedKeys.v25943,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), mark52, mark128, template251, [
       (EN.Certificate.SharedKeys.v18904, maskMove237), (EN.Certificate.SharedKeys.v25929,
       maskMove981)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), mark52, mark129, template251, [
       (EN.Certificate.SharedKeys.v18913, maskMove236), (EN.Certificate.SharedKeys.v25950,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), mark52, mark130, template251, [
       (EN.Certificate.SharedKeys.v18917, maskMove236), (EN.Certificate.SharedKeys.v25956,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), mark52, mark131, template251, [
       (EN.Certificate.SharedKeys.v18913, maskMove237), (EN.Certificate.SharedKeys.v25947,
       maskMove982)]⟩,
     ⟨(blockIndex 52), (blockIndex 132), mark52, mark132, template251, [
       (EN.Certificate.SharedKeys.v18917, maskMove237), (EN.Certificate.SharedKeys.v25952,
       maskMove981)]⟩,
     ⟨(blockIndex 52), (blockIndex 133), mark52, mark133, template252, [
       (EN.Certificate.SharedKeys.v22558, maskMove246), (EN.Certificate.SharedKeys.v26858,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 134), mark52, mark134, template252, [
       (EN.Certificate.SharedKeys.v22550, maskMove247), (EN.Certificate.SharedKeys.v26848,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 135), mark52, mark135, template252, [
       (EN.Certificate.SharedKeys.v22565, maskMove246), (EN.Certificate.SharedKeys.v26867,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 136), mark52, mark136, template252, [
       (EN.Certificate.SharedKeys.v22570, maskMove246), (EN.Certificate.SharedKeys.v26875,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 137), mark52, mark137, template252, [
       (EN.Certificate.SharedKeys.v22555, maskMove247), (EN.Certificate.SharedKeys.v26900,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 138), mark52, mark138, template252, [
       (EN.Certificate.SharedKeys.v22571, maskMove247), (EN.Certificate.SharedKeys.v26903,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 139), mark52, mark139, template252, [
       (EN.Certificate.SharedKeys.v22572, maskMove247), (EN.Certificate.SharedKeys.v26888,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 140), mark52, mark140, template252, [
       (EN.Certificate.SharedKeys.v22563, maskMove247), (EN.Certificate.SharedKeys.v26882,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 141), mark52, mark141, template252, [
       (EN.Certificate.SharedKeys.v22573, maskMove247), (EN.Certificate.SharedKeys.v26893,
       maskMove994)]⟩,
     ⟨(blockIndex 52), (blockIndex 142), mark52, mark142, template253, [
       (EN.Certificate.SharedKeys.v22626, maskMove249), (EN.Certificate.SharedKeys.v26936,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 143), mark52, mark143, template253, [
       (EN.Certificate.SharedKeys.v22617, maskMove249), (EN.Certificate.SharedKeys.v26926,
       maskMove997)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9152
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9184


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 144), mark52, mark144, template253, [
      (EN.Certificate.SharedKeys.v22633, maskMove249), (EN.Certificate.SharedKeys.v26945,
      maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 145), mark52, mark145, template253, [
       (EN.Certificate.SharedKeys.v22638, maskMove249), (EN.Certificate.SharedKeys.v26953,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 146), mark52, mark146, template253, [
       (EN.Certificate.SharedKeys.v22626, maskMove250), (EN.Certificate.SharedKeys.v26915,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 147), mark52, mark147, template253, [
       (EN.Certificate.SharedKeys.v22643, maskMove249), (EN.Certificate.SharedKeys.v26978,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 148), mark52, mark148, template253, [
       (EN.Certificate.SharedKeys.v22649, maskMove249), (EN.Certificate.SharedKeys.v26981,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 149), mark52, mark149, template253, [
       (EN.Certificate.SharedKeys.v22648, maskMove249), (EN.Certificate.SharedKeys.v26966,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 150), mark52, mark150, template253, [
       (EN.Certificate.SharedKeys.v22643, maskMove250), (EN.Certificate.SharedKeys.v26960,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 151), mark52, mark151, template253, [
       (EN.Certificate.SharedKeys.v22649, maskMove250), (EN.Certificate.SharedKeys.v26971,
       maskMove997)]⟩,
     ⟨(blockIndex 52), (blockIndex 152), mark52, mark152, template254, [
       (EN.Certificate.SharedKeys.v05291, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 153), mark52, mark153, template255, [
       (EN.Certificate.SharedKeys.v21840, maskMove330), (EN.Certificate.SharedKeys.v27518,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 154), mark52, mark154, template254, [
       (EN.Certificate.SharedKeys.v05249, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 155), mark52, mark155, template255, [
       (EN.Certificate.SharedKeys.v21824, maskMove330), (EN.Certificate.SharedKeys.v27526,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 156), mark52, mark156, template254, [
       (EN.Certificate.SharedKeys.v05326, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 157), mark52, mark157, template255, [
       (EN.Certificate.SharedKeys.v21841, maskMove330), (EN.Certificate.SharedKeys.v27533,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 158), mark52, mark158, template254, [
       (EN.Certificate.SharedKeys.v05354, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 159), mark52, mark159, template255, [
       (EN.Certificate.SharedKeys.v21838, maskMove330), (EN.Certificate.SharedKeys.v27539,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 160), mark52, mark160, template254, [
       (EN.Certificate.SharedKeys.v05375, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 161), mark52, mark161, template255, [
       (EN.Certificate.SharedKeys.v21831, maskMove330), (EN.Certificate.SharedKeys.v27551,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 162), mark52, mark162, template254, [
       (EN.Certificate.SharedKeys.v05396, maskMove16)]⟩,
     ⟨(blockIndex 52), (blockIndex 163), mark52, mark163, template255, [
       (EN.Certificate.SharedKeys.v21842, maskMove330), (EN.Certificate.SharedKeys.v27553,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 164), mark52, mark164, template255, [
       (EN.Certificate.SharedKeys.v21839, maskMove330), (EN.Certificate.SharedKeys.v27548,
       maskMove1080)]⟩,
     ⟨(blockIndex 52), (blockIndex 165), mark52, mark165, template256, [
       (EN.Certificate.SharedKeys.v24191, maskMove333), (EN.Certificate.SharedKeys.v27573,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 166), mark52, mark166, template256, [
       (EN.Certificate.SharedKeys.v24177, maskMove333), (EN.Certificate.SharedKeys.v27581,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 167), mark52, mark167, template256, [
       (EN.Certificate.SharedKeys.v24193, maskMove333), (EN.Certificate.SharedKeys.v27588,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 168), mark52, mark168, template256, [
       (EN.Certificate.SharedKeys.v24192, maskMove333), (EN.Certificate.SharedKeys.v27594,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 169), mark52, mark169, template256, [
       (EN.Certificate.SharedKeys.v24192, maskMove334), (EN.Certificate.SharedKeys.v27564,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 170), mark52, mark170, template256, [
       (EN.Certificate.SharedKeys.v24184, maskMove333), (EN.Certificate.SharedKeys.v27606,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 171), mark52, mark171, template256, [
       (EN.Certificate.SharedKeys.v24194, maskMove333), (EN.Certificate.SharedKeys.v27608,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 172), mark52, mark172, template256, [
       (EN.Certificate.SharedKeys.v24195, maskMove333), (EN.Certificate.SharedKeys.v27603,
       maskMove1082)]⟩,
     ⟨(blockIndex 52), (blockIndex 173), mark52, mark173, template257, [
       (EN.Certificate.SharedKeys.v24652, maskMove348), (EN.Certificate.SharedKeys.v27822,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 174), mark52, mark174, template257, [
       (EN.Certificate.SharedKeys.v24660, maskMove348), (EN.Certificate.SharedKeys.v27831,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 175), mark52, mark175, template257, [
       (EN.Certificate.SharedKeys.v24670, maskMove348), (EN.Certificate.SharedKeys.v27839,
       maskMove1089)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9184
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9216


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 176), mark52, mark176, template257, [
      (EN.Certificate.SharedKeys.v24666, maskMove348), (EN.Certificate.SharedKeys.v27846,
      maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 177), mark52, mark177, template257, [
       (EN.Certificate.SharedKeys.v24660, maskMove349), (EN.Certificate.SharedKeys.v27864,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 178), mark52, mark178, template257, [
       (EN.Certificate.SharedKeys.v24670, maskMove349), (EN.Certificate.SharedKeys.v27866,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 179), mark52, mark179, template257, [
       (EN.Certificate.SharedKeys.v24666, maskMove349), (EN.Certificate.SharedKeys.v27852,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 180), mark52, mark180, template257, [
       (EN.Certificate.SharedKeys.v24673, maskMove348), (EN.Certificate.SharedKeys.v27861,
       maskMove1089)]⟩,
     ⟨(blockIndex 52), (blockIndex 181), mark52, mark181, template258, [
       (EN.Certificate.SharedKeys.v24809, maskMove351), (EN.Certificate.SharedKeys.v27888,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 182), mark52, mark182, template258, [
       (EN.Certificate.SharedKeys.v24818, maskMove351), (EN.Certificate.SharedKeys.v27897,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 183), mark52, mark183, template258, [
       (EN.Certificate.SharedKeys.v24839, maskMove351), (EN.Certificate.SharedKeys.v27905,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 184), mark52, mark184, template258, [
       (EN.Certificate.SharedKeys.v24833, maskMove351), (EN.Certificate.SharedKeys.v27912,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 185), mark52, mark185, template258, [
       (EN.Certificate.SharedKeys.v24826, maskMove351), (EN.Certificate.SharedKeys.v27878,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 186), mark52, mark186, template258, [
       (EN.Certificate.SharedKeys.v24844, maskMove351), (EN.Certificate.SharedKeys.v27930,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 187), mark52, mark187, template258, [
       (EN.Certificate.SharedKeys.v24851, maskMove351), (EN.Certificate.SharedKeys.v27932,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 188), mark52, mark188, template258, [
       (EN.Certificate.SharedKeys.v24848, maskMove351), (EN.Certificate.SharedKeys.v27918,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 189), mark52, mark189, template258, [
       (EN.Certificate.SharedKeys.v24854, maskMove351), (EN.Certificate.SharedKeys.v27927,
       maskMove1091)]⟩,
     ⟨(blockIndex 52), (blockIndex 190), mark52, mark190, template259, [
       (EN.Certificate.SharedKeys.v22253, maskMove381), (EN.Certificate.SharedKeys.v28321,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 191), mark52, mark191, template259, [
       (EN.Certificate.SharedKeys.v22229, maskMove381), (EN.Certificate.SharedKeys.v28330,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 192), mark52, mark192, template259, [
       (EN.Certificate.SharedKeys.v22254, maskMove381), (EN.Certificate.SharedKeys.v28338,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 193), mark52, mark193, template259, [
       (EN.Certificate.SharedKeys.v22251, maskMove381), (EN.Certificate.SharedKeys.v28345,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 194), mark52, mark194, template259, [
       (EN.Certificate.SharedKeys.v22237, maskMove381), (EN.Certificate.SharedKeys.v28363,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 195), mark52, mark195, template259, [
       (EN.Certificate.SharedKeys.v22255, maskMove381), (EN.Certificate.SharedKeys.v28365,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 196), mark52, mark196, template259, [
       (EN.Certificate.SharedKeys.v22244, maskMove381), (EN.Certificate.SharedKeys.v28351,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 197), mark52, mark197, template259, [
       (EN.Certificate.SharedKeys.v22252, maskMove381), (EN.Certificate.SharedKeys.v28360,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 198), mark52, mark198, template260, [
       (EN.Certificate.SharedKeys.v24253, maskMove383), (EN.Certificate.SharedKeys.v28387,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 199), mark52, mark199, template260, [
       (EN.Certificate.SharedKeys.v24239, maskMove383), (EN.Certificate.SharedKeys.v28396,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 200), mark52, mark200, template260, [
       (EN.Certificate.SharedKeys.v24254, maskMove384), (EN.Certificate.SharedKeys.v28404,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 201), mark52, mark201, template260, [
       (EN.Certificate.SharedKeys.v24254, maskMove383), (EN.Certificate.SharedKeys.v28411,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 202), mark52, mark202, template260, [
       (EN.Certificate.SharedKeys.v24253, maskMove384), (EN.Certificate.SharedKeys.v28377,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 203), mark52, mark203, template260, [
       (EN.Certificate.SharedKeys.v24245, maskMove383), (EN.Certificate.SharedKeys.v28429,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 204), mark52, mark204, template260, [
       (EN.Certificate.SharedKeys.v24255, maskMove383), (EN.Certificate.SharedKeys.v28431,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 205), mark52, mark205, template260, [
       (EN.Certificate.SharedKeys.v24245, maskMove384), (EN.Certificate.SharedKeys.v28417,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 206), mark52, mark206, template260, [
       (EN.Certificate.SharedKeys.v24255, maskMove384), (EN.Certificate.SharedKeys.v28426,
       maskMove1132)]⟩,
     ⟨(blockIndex 52), (blockIndex 207), mark52, mark207, template261, [
       (EN.Certificate.SharedKeys.v25811, maskMove392), (EN.Certificate.SharedKeys.v29013,
       maskMove1143)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9216
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9248


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 208), mark52, mark208, template261, [
      (EN.Certificate.SharedKeys.v25786, maskMove392), (EN.Certificate.SharedKeys.v29022,
      maskMove1143)]⟩,
     ⟨(blockIndex 52), (blockIndex 209), mark52, mark209, template261, [
       (EN.Certificate.SharedKeys.v25813, maskMove392), (EN.Certificate.SharedKeys.v29029,
       maskMove1143)]⟩,
     ⟨(blockIndex 52), (blockIndex 210), mark52, mark210, template261, [
       (EN.Certificate.SharedKeys.v25812, maskMove392), (EN.Certificate.SharedKeys.v29034,
       maskMove1143)]⟩,
     ⟨(blockIndex 52), (blockIndex 211), mark52, mark211, template261, [
       (EN.Certificate.SharedKeys.v25795, maskMove392), (EN.Certificate.SharedKeys.v29036,
       maskMove1144)]⟩,
     ⟨(blockIndex 52), (blockIndex 212), mark52, mark212, template261, [
       (EN.Certificate.SharedKeys.v25815, maskMove392), (EN.Certificate.SharedKeys.v29038,
       maskMove1143)]⟩,
     ⟨(blockIndex 52), (blockIndex 213), mark52, mark213, template261, [
       (EN.Certificate.SharedKeys.v25814, maskMove392), (EN.Certificate.SharedKeys.v29021,
       maskMove1144)]⟩,
     ⟨(blockIndex 52), (blockIndex 214), mark52, mark214, template261, [
       (EN.Certificate.SharedKeys.v25803, maskMove392), (EN.Certificate.SharedKeys.v29012,
       maskMove1144)]⟩,
     ⟨(blockIndex 52), (blockIndex 215), mark52, mark215, template261, [
       (EN.Certificate.SharedKeys.v25816, maskMove392), (EN.Certificate.SharedKeys.v29033,
       maskMove1144)]⟩,
     ⟨(blockIndex 52), (blockIndex 216), mark52, mark216, template262, [
       (EN.Certificate.SharedKeys.v26477, maskMove395), (EN.Certificate.SharedKeys.v29056,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 217), mark52, mark217, template262, [
       (EN.Certificate.SharedKeys.v26461, maskMove395), (EN.Certificate.SharedKeys.v29065,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 218), mark52, mark218, template262, [
       (EN.Certificate.SharedKeys.v26478, maskMove396), (EN.Certificate.SharedKeys.v29072,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 219), mark52, mark219, template262, [
       (EN.Certificate.SharedKeys.v26478, maskMove395), (EN.Certificate.SharedKeys.v29077,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 220), mark52, mark220, template262, [
       (EN.Certificate.SharedKeys.v26477, maskMove396), (EN.Certificate.SharedKeys.v29045,
       maskMove1147)]⟩,
     ⟨(blockIndex 52), (blockIndex 221), mark52, mark221, template262, [
       (EN.Certificate.SharedKeys.v26468, maskMove395), (EN.Certificate.SharedKeys.v29079,
       maskMove1147)]⟩,
     ⟨(blockIndex 52), (blockIndex 222), mark52, mark222, template262, [
       (EN.Certificate.SharedKeys.v26480, maskMove395), (EN.Certificate.SharedKeys.v29081,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 223), mark52, mark223, template262, [
       (EN.Certificate.SharedKeys.v26479, maskMove395), (EN.Certificate.SharedKeys.v29064,
       maskMove1147)]⟩,
     ⟨(blockIndex 52), (blockIndex 224), mark52, mark224, template262, [
       (EN.Certificate.SharedKeys.v26468, maskMove396), (EN.Certificate.SharedKeys.v29055,
       maskMove1147)]⟩,
     ⟨(blockIndex 52), (blockIndex 225), mark52, mark225, template262, [
       (EN.Certificate.SharedKeys.v26480, maskMove396), (EN.Certificate.SharedKeys.v29076,
       maskMove1147)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), mark52, mark226, template263, [
       (EN.Certificate.SharedKeys.v26002, maskMove502), (EN.Certificate.SharedKeys.v29120,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 227), mark52, mark227, template263, [
       (EN.Certificate.SharedKeys.v25984, maskMove502), (EN.Certificate.SharedKeys.v29114,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 228), mark52, mark228, template263, [
       (EN.Certificate.SharedKeys.v26000, maskMove502), (EN.Certificate.SharedKeys.v29125,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 229), mark52, mark229, template263, [
       (EN.Certificate.SharedKeys.v26001, maskMove502), (EN.Certificate.SharedKeys.v29129,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 230), mark52, mark230, template263, [
       (EN.Certificate.SharedKeys.v25992, maskMove502), (EN.Certificate.SharedKeys.v29132,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 231), mark52, mark231, template263, [
       (EN.Certificate.SharedKeys.v26004, maskMove502), (EN.Certificate.SharedKeys.v29135,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 232), mark52, mark232, template263, [
       (EN.Certificate.SharedKeys.v26003, maskMove502), (EN.Certificate.SharedKeys.v29090,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 233), mark52, mark233, template263, [
       (EN.Certificate.SharedKeys.v26005, maskMove502), (EN.Certificate.SharedKeys.v29107,
       maskMove1246)]⟩,
     ⟨(blockIndex 52), (blockIndex 234), mark52, mark234, template264, [
       (EN.Certificate.SharedKeys.v26564, maskMove504), (EN.Certificate.SharedKeys.v29186,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 235), mark52, mark235, template264, [
       (EN.Certificate.SharedKeys.v26544, maskMove504), (EN.Certificate.SharedKeys.v29180,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 236), mark52, mark236, template264, [
       (EN.Certificate.SharedKeys.v26563, maskMove504), (EN.Certificate.SharedKeys.v29191,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 237), mark52, mark237, template264, [
       (EN.Certificate.SharedKeys.v26565, maskMove504), (EN.Certificate.SharedKeys.v29195,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 238), mark52, mark238, template264, [
       (EN.Certificate.SharedKeys.v26562, maskMove504), (EN.Certificate.SharedKeys.v29146,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 239), mark52, mark239, template264, [
       (EN.Certificate.SharedKeys.v26553, maskMove504), (EN.Certificate.SharedKeys.v29198,
       maskMove1249)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9248
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9280


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 240), mark52, mark240, template264, [
      (EN.Certificate.SharedKeys.v26568, maskMove504), (EN.Certificate.SharedKeys.v29201,
      maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 241), mark52, mark241, template264, [
       (EN.Certificate.SharedKeys.v26566, maskMove504), (EN.Certificate.SharedKeys.v29156,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 242), mark52, mark242, template264, [
       (EN.Certificate.SharedKeys.v26567, maskMove504), (EN.Certificate.SharedKeys.v29173,
       maskMove1249)]⟩,
     ⟨(blockIndex 52), (blockIndex 243), mark52, mark243, template265, [
       (EN.Certificate.SharedKeys.v28152, maskMove513), (EN.Certificate.SharedKeys.v29396,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 244), mark52, mark244, template265, [
       (EN.Certificate.SharedKeys.v28143, maskMove513), (EN.Certificate.SharedKeys.v29390,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 245), mark52, mark245, template265, [
       (EN.Certificate.SharedKeys.v28160, maskMove513), (EN.Certificate.SharedKeys.v29401,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 246), mark52, mark246, template265, [
       (EN.Certificate.SharedKeys.v28167, maskMove513), (EN.Certificate.SharedKeys.v29405,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 247), mark52, mark247, template265, [
       (EN.Certificate.SharedKeys.v28185, maskMove513), (EN.Certificate.SharedKeys.v29408,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 248), mark52, mark248, template265, [
       (EN.Certificate.SharedKeys.v28188, maskMove513), (EN.Certificate.SharedKeys.v29411,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 249), mark52, mark249, template265, [
       (EN.Certificate.SharedKeys.v28173, maskMove513), (EN.Certificate.SharedKeys.v29356,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 250), mark52, mark250, template265, [
       (EN.Certificate.SharedKeys.v28178, maskMove513), (EN.Certificate.SharedKeys.v29366,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 251), mark52, mark251, template265, [
       (EN.Certificate.SharedKeys.v28182, maskMove513), (EN.Certificate.SharedKeys.v29383,
       maskMove1256)]⟩,
     ⟨(blockIndex 52), (blockIndex 252), mark52, mark252, template266, [
       (EN.Certificate.SharedKeys.v28218, maskMove515), (EN.Certificate.SharedKeys.v29474,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 253), mark52, mark253, template266, [
       (EN.Certificate.SharedKeys.v28209, maskMove515), (EN.Certificate.SharedKeys.v29468,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 254), mark52, mark254, template266, [
       (EN.Certificate.SharedKeys.v28226, maskMove515), (EN.Certificate.SharedKeys.v29479,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 255), mark52, mark255, template266, [
       (EN.Certificate.SharedKeys.v28233, maskMove515), (EN.Certificate.SharedKeys.v29483,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 256), mark52, mark256, template266, [
       (EN.Certificate.SharedKeys.v28199, maskMove515), (EN.Certificate.SharedKeys.v29423,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 257), mark52, mark257, template266, [
       (EN.Certificate.SharedKeys.v28251, maskMove515), (EN.Certificate.SharedKeys.v29486,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 258), mark52, mark258, template266, [
       (EN.Certificate.SharedKeys.v28254, maskMove515), (EN.Certificate.SharedKeys.v29489,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 259), mark52, mark259, template266, [
       (EN.Certificate.SharedKeys.v28239, maskMove515), (EN.Certificate.SharedKeys.v29434,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 260), mark52, mark260, template266, [
       (EN.Certificate.SharedKeys.v28244, maskMove515), (EN.Certificate.SharedKeys.v29444,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 261), mark52, mark261, template266, [
       (EN.Certificate.SharedKeys.v28248, maskMove515), (EN.Certificate.SharedKeys.v29461,
       maskMove1258)]⟩,
     ⟨(blockIndex 52), (blockIndex 262), mark52, mark262, template267, [
       (EN.Certificate.SharedKeys.v26136, maskMove551), (EN.Certificate.SharedKeys.v29252,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 263), mark52, mark263, template267, [
       (EN.Certificate.SharedKeys.v26109, maskMove551), (EN.Certificate.SharedKeys.v29246,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 264), mark52, mark264, template267, [
       (EN.Certificate.SharedKeys.v26134, maskMove551), (EN.Certificate.SharedKeys.v29257,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 265), mark52, mark265, template267, [
       (EN.Certificate.SharedKeys.v26135, maskMove551), (EN.Certificate.SharedKeys.v29261,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 266), mark52, mark266, template267, [
       (EN.Certificate.SharedKeys.v26126, maskMove551), (EN.Certificate.SharedKeys.v29264,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 267), mark52, mark267, template267, [
       (EN.Certificate.SharedKeys.v26138, maskMove551), (EN.Certificate.SharedKeys.v29267,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 268), mark52, mark268, template267, [
       (EN.Certificate.SharedKeys.v26118, maskMove551), (EN.Certificate.SharedKeys.v29212,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 269), mark52, mark269, template267, [
       (EN.Certificate.SharedKeys.v26137, maskMove551), (EN.Certificate.SharedKeys.v29222,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 270), mark52, mark270, template267, [
       (EN.Certificate.SharedKeys.v26139, maskMove551), (EN.Certificate.SharedKeys.v29239,
       maskMove1320)]⟩,
     ⟨(blockIndex 52), (blockIndex 271), mark52, mark271, template268, [
       (EN.Certificate.SharedKeys.v26685, maskMove553), (EN.Certificate.SharedKeys.v29330,
       maskMove1322)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9280
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9312


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 272), mark52, mark272, template268, [
      (EN.Certificate.SharedKeys.v26655, maskMove553), (EN.Certificate.SharedKeys.v29324,
      maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 273), mark52, mark273, template268, [
       (EN.Certificate.SharedKeys.v26684, maskMove553), (EN.Certificate.SharedKeys.v29335,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 274), mark52, mark274, template268, [
       (EN.Certificate.SharedKeys.v26686, maskMove553), (EN.Certificate.SharedKeys.v29339,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 275), mark52, mark275, template268, [
       (EN.Certificate.SharedKeys.v26683, maskMove553), (EN.Certificate.SharedKeys.v29279,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 276), mark52, mark276, template268, [
       (EN.Certificate.SharedKeys.v26674, maskMove553), (EN.Certificate.SharedKeys.v29342,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 277), mark52, mark277, template268, [
       (EN.Certificate.SharedKeys.v26689, maskMove553), (EN.Certificate.SharedKeys.v29345,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 278), mark52, mark278, template268, [
       (EN.Certificate.SharedKeys.v26665, maskMove553), (EN.Certificate.SharedKeys.v29290,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 279), mark52, mark279, template268, [
       (EN.Certificate.SharedKeys.v26687, maskMove553), (EN.Certificate.SharedKeys.v29300,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 280), mark52, mark280, template268, [
       (EN.Certificate.SharedKeys.v26688, maskMove553), (EN.Certificate.SharedKeys.v29317,
       maskMove1322)]⟩,
     ⟨(blockIndex 52), (blockIndex 281), mark52, mark281, template269, [
       (EN.Certificate.SharedKeys.v28937, maskMove560), (EN.Certificate.SharedKeys.v29552,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 282), mark52, mark282, template269, [
       (EN.Certificate.SharedKeys.v28928, maskMove560), (EN.Certificate.SharedKeys.v29546,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 283), mark52, mark283, template269, [
       (EN.Certificate.SharedKeys.v28944, maskMove560), (EN.Certificate.SharedKeys.v29557,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 284), mark52, mark284, template269, [
       (EN.Certificate.SharedKeys.v28949, maskMove560), (EN.Certificate.SharedKeys.v29561,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 285), mark52, mark285, template269, [
       (EN.Certificate.SharedKeys.v28952, maskMove560), (EN.Certificate.SharedKeys.v29564,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 286), mark52, mark286, template269, [
       (EN.Certificate.SharedKeys.v28955, maskMove560), (EN.Certificate.SharedKeys.v29567,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 287), mark52, mark287, template269, [
       (EN.Certificate.SharedKeys.v28937, maskMove561), (EN.Certificate.SharedKeys.v29512,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 288), mark52, mark288, template269, [
       (EN.Certificate.SharedKeys.v28928, maskMove561), (EN.Certificate.SharedKeys.v29501,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 289), mark52, mark289, template269, [
       (EN.Certificate.SharedKeys.v28944, maskMove561), (EN.Certificate.SharedKeys.v29522,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 290), mark52, mark290, template269, [
       (EN.Certificate.SharedKeys.v28949, maskMove561), (EN.Certificate.SharedKeys.v29539,
       maskMove1330)]⟩,
     ⟨(blockIndex 52), (blockIndex 291), mark52, mark291, template270, [
       (EN.Certificate.SharedKeys.v28983, maskMove563), (EN.Certificate.SharedKeys.v29643,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 292), mark52, mark292, template270, [
       (EN.Certificate.SharedKeys.v28974, maskMove563), (EN.Certificate.SharedKeys.v29637,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 293), mark52, mark293, template270, [
       (EN.Certificate.SharedKeys.v28990, maskMove563), (EN.Certificate.SharedKeys.v29648,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 294), mark52, mark294, template270, [
       (EN.Certificate.SharedKeys.v28995, maskMove563), (EN.Certificate.SharedKeys.v29652,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 295), mark52, mark295, template270, [
       (EN.Certificate.SharedKeys.v28963, maskMove563), (EN.Certificate.SharedKeys.v29580,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 296), mark52, mark296, template270, [
       (EN.Certificate.SharedKeys.v28998, maskMove563), (EN.Certificate.SharedKeys.v29655,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 297), mark52, mark297, template270, [
       (EN.Certificate.SharedKeys.v29001, maskMove563), (EN.Certificate.SharedKeys.v29658,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 298), mark52, mark298, template270, [
       (EN.Certificate.SharedKeys.v28983, maskMove564), (EN.Certificate.SharedKeys.v29603,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 299), mark52, mark299, template270, [
       (EN.Certificate.SharedKeys.v28974, maskMove564), (EN.Certificate.SharedKeys.v29592,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 300), mark52, mark300, template270, [
       (EN.Certificate.SharedKeys.v28990, maskMove564), (EN.Certificate.SharedKeys.v29613,
       maskMove1335)]⟩,
     ⟨(blockIndex 52), (blockIndex 301), mark52, mark301, template270, [
       (EN.Certificate.SharedKeys.v28995, maskMove564), (EN.Certificate.SharedKeys.v29630,
       maskMove1335)]⟩,
     ⟨(blockIndex 53), (blockIndex 53), mark53, mark53, template271, [
       (EN.Certificate.SharedKeys.v17205, maskMove142), (EN.Certificate.SharedKeys.v22435,
       maskMove886)]⟩,
     ⟨(blockIndex 53), (blockIndex 54), mark53, mark54, template271, [
       (EN.Certificate.SharedKeys.v17198, maskMove142), (EN.Certificate.SharedKeys.v22436,
       maskMove886)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9312
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9344


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 55), mark53, mark55, template271, [
      (EN.Certificate.SharedKeys.v17206, maskMove142), (EN.Certificate.SharedKeys.v22438,
      maskMove886)]⟩,
     ⟨(blockIndex 53), (blockIndex 56), mark53, mark56, template271, [
       (EN.Certificate.SharedKeys.v17208, maskMove142), (EN.Certificate.SharedKeys.v22439,
       maskMove886)]⟩,
     ⟨(blockIndex 53), (blockIndex 57), mark53, mark57, template271, [
       (EN.Certificate.SharedKeys.v17207, maskMove143), (EN.Certificate.SharedKeys.v22437,
       maskMove887)]⟩,
     ⟨(blockIndex 53), (blockIndex 58), mark53, mark58, template271, [
       (EN.Certificate.SharedKeys.v17209, maskMove142), (EN.Certificate.SharedKeys.v22440,
       maskMove886)]⟩,
     ⟨(blockIndex 53), (blockIndex 59), mark53, mark59, template271, [
       (EN.Certificate.SharedKeys.v17211, maskMove142), (EN.Certificate.SharedKeys.v22441,
       maskMove886)]⟩,
     ⟨(blockIndex 53), (blockIndex 60), mark53, mark60, template271, [
       (EN.Certificate.SharedKeys.v17210, maskMove143), (EN.Certificate.SharedKeys.v22442,
       maskMove887)]⟩,
     ⟨(blockIndex 53), (blockIndex 61), mark53, mark61, template272, [
       (EN.Certificate.SharedKeys.v18678, maskMove146), (EN.Certificate.SharedKeys.v23010,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 62), mark53, mark62, template272, [
       (EN.Certificate.SharedKeys.v18679, maskMove146), (EN.Certificate.SharedKeys.v23011,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 63), mark53, mark63, template272, [
       (EN.Certificate.SharedKeys.v18681, maskMove146), (EN.Certificate.SharedKeys.v23013,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 64), mark53, mark64, template272, [
       (EN.Certificate.SharedKeys.v18682, maskMove146), (EN.Certificate.SharedKeys.v23014,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 65), mark53, mark65, template272, [
       (EN.Certificate.SharedKeys.v18683, maskMove146), (EN.Certificate.SharedKeys.v23015,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 66), mark53, mark66, template272, [
       (EN.Certificate.SharedKeys.v18685, maskMove146), (EN.Certificate.SharedKeys.v23017,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 67), mark53, mark67, template272, [
       (EN.Certificate.SharedKeys.v18684, maskMove146), (EN.Certificate.SharedKeys.v23016,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 68), mark53, mark68, template272, [
       (EN.Certificate.SharedKeys.v18686, maskMove146), (EN.Certificate.SharedKeys.v23018,
       maskMove889)]⟩,
     ⟨(blockIndex 53), (blockIndex 69), mark53, mark69, template273, [
       (EN.Certificate.SharedKeys.v18791, maskMove149), (EN.Certificate.SharedKeys.v23118,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 70), mark53, mark70, template273, [
       (EN.Certificate.SharedKeys.v18792, maskMove149), (EN.Certificate.SharedKeys.v23119,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 71), mark53, mark71, template273, [
       (EN.Certificate.SharedKeys.v18795, maskMove149), (EN.Certificate.SharedKeys.v23121,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 72), mark53, mark72, template273, [
       (EN.Certificate.SharedKeys.v18796, maskMove149), (EN.Certificate.SharedKeys.v23122,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 73), mark53, mark73, template273, [
       (EN.Certificate.SharedKeys.v18793, maskMove149), (EN.Certificate.SharedKeys.v23119,
       maskMove893)]⟩,
     ⟨(blockIndex 53), (blockIndex 74), mark53, mark74, template273, [
       (EN.Certificate.SharedKeys.v18797, maskMove149), (EN.Certificate.SharedKeys.v23123,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 75), mark53, mark75, template273, [
       (EN.Certificate.SharedKeys.v18799, maskMove149), (EN.Certificate.SharedKeys.v23124,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 76), mark53, mark76, template273, [
       (EN.Certificate.SharedKeys.v18798, maskMove149), (EN.Certificate.SharedKeys.v23123,
       maskMove893)]⟩,
     ⟨(blockIndex 53), (blockIndex 77), mark53, mark77, template273, [
       (EN.Certificate.SharedKeys.v18800, maskMove149), (EN.Certificate.SharedKeys.v23125,
       maskMove892)]⟩,
     ⟨(blockIndex 53), (blockIndex 91), mark53, mark91, template274, [
       (EN.Certificate.SharedKeys.v18353, maskMove178), (EN.Certificate.SharedKeys.v25726,
       maskMove923)]⟩,
     ⟨(blockIndex 53), (blockIndex 92), mark53, mark92, template274, [
       (EN.Certificate.SharedKeys.v18345, maskMove178), (EN.Certificate.SharedKeys.v25728,
       maskMove922)]⟩,
     ⟨(blockIndex 53), (blockIndex 93), mark53, mark93, template274, [
       (EN.Certificate.SharedKeys.v18345, maskMove179), (EN.Certificate.SharedKeys.v25728,
       maskMove928)]⟩,
     ⟨(blockIndex 53), (blockIndex 94), mark53, mark94, template274, [
       (EN.Certificate.SharedKeys.v18355, maskMove178), (EN.Certificate.SharedKeys.v25729,
       maskMove923)]⟩,
     ⟨(blockIndex 53), (blockIndex 95), mark53, mark95, template274, [
       (EN.Certificate.SharedKeys.v18354, maskMove178), (EN.Certificate.SharedKeys.v25727,
       maskMove922)]⟩,
     ⟨(blockIndex 53), (blockIndex 96), mark53, mark96, template274, [
       (EN.Certificate.SharedKeys.v18356, maskMove178), (EN.Certificate.SharedKeys.v25730,
       maskMove922)]⟩,
     ⟨(blockIndex 53), (blockIndex 97), mark53, mark97, template274, [
       (EN.Certificate.SharedKeys.v18356, maskMove179), (EN.Certificate.SharedKeys.v25730,
       maskMove923)]⟩,
     ⟨(blockIndex 53), (blockIndex 98), mark53, mark98, template274, [
       (EN.Certificate.SharedKeys.v18357, maskMove179), (EN.Certificate.SharedKeys.v25732,
       maskMove922)]⟩,
     ⟨(blockIndex 53), (blockIndex 99), mark53, mark99, template275, [
       (EN.Certificate.SharedKeys.v22281, maskMove181), (EN.Certificate.SharedKeys.v26316,
       maskMove932)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9344
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9376


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 100), mark53, mark100, template275, [
      (EN.Certificate.SharedKeys.v22272, maskMove181), (EN.Certificate.SharedKeys.v26318,
      maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 101), mark53, mark101, template275, [
       (EN.Certificate.SharedKeys.v22282, maskMove181), (EN.Certificate.SharedKeys.v26319,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 102), mark53, mark102, template275, [
       (EN.Certificate.SharedKeys.v22284, maskMove181), (EN.Certificate.SharedKeys.v26320,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 103), mark53, mark103, template275, [
       (EN.Certificate.SharedKeys.v22285, maskMove181), (EN.Certificate.SharedKeys.v26322,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 104), mark53, mark104, template275, [
       (EN.Certificate.SharedKeys.v22287, maskMove181), (EN.Certificate.SharedKeys.v26323,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 105), mark53, mark105, template275, [
       (EN.Certificate.SharedKeys.v22288, maskMove181), (EN.Certificate.SharedKeys.v26321,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 106), mark53, mark106, template275, [
       (EN.Certificate.SharedKeys.v22289, maskMove181), (EN.Certificate.SharedKeys.v26325,
       maskMove932)]⟩,
     ⟨(blockIndex 53), (blockIndex 107), mark53, mark107, template276, [
       (EN.Certificate.SharedKeys.v22444, maskMove184), (EN.Certificate.SharedKeys.v26382,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 108), mark53, mark108, template276, [
       (EN.Certificate.SharedKeys.v22436, maskMove184), (EN.Certificate.SharedKeys.v26385,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 109), mark53, mark109, template276, [
       (EN.Certificate.SharedKeys.v22445, maskMove184), (EN.Certificate.SharedKeys.v26386,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 110), mark53, mark110, template276, [
       (EN.Certificate.SharedKeys.v22447, maskMove184), (EN.Certificate.SharedKeys.v26387,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 111), mark53, mark111, template276, [
       (EN.Certificate.SharedKeys.v22445, maskMove185), (EN.Certificate.SharedKeys.v26383,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 112), mark53, mark112, template276, [
       (EN.Certificate.SharedKeys.v22448, maskMove184), (EN.Certificate.SharedKeys.v26389,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 113), mark53, mark113, template276, [
       (EN.Certificate.SharedKeys.v22450, maskMove184), (EN.Certificate.SharedKeys.v26390,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 114), mark53, mark114, template276, [
       (EN.Certificate.SharedKeys.v22450, maskMove185), (EN.Certificate.SharedKeys.v26388,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 115), mark53, mark115, template276, [
       (EN.Certificate.SharedKeys.v22451, maskMove184), (EN.Certificate.SharedKeys.v26392,
       maskMove934)]⟩,
     ⟨(blockIndex 53), (blockIndex 116), mark53, mark116, template277, [
       (EN.Certificate.SharedKeys.v19162, maskMove235), (EN.Certificate.SharedKeys.v26337,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 117), mark53, mark117, template277, [
       (EN.Certificate.SharedKeys.v19145, maskMove235), (EN.Certificate.SharedKeys.v26318,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 118), mark53, mark118, template277, [
       (EN.Certificate.SharedKeys.v19154, maskMove235), (EN.Certificate.SharedKeys.v26328,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 119), mark53, mark119, template277, [
       (EN.Certificate.SharedKeys.v19164, maskMove235), (EN.Certificate.SharedKeys.v26339,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 120), mark53, mark120, template277, [
       (EN.Certificate.SharedKeys.v19165, maskMove235), (EN.Certificate.SharedKeys.v26341,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 121), mark53, mark121, template277, [
       (EN.Certificate.SharedKeys.v19168, maskMove235), (EN.Certificate.SharedKeys.v26345,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 122), mark53, mark122, template277, [
       (EN.Certificate.SharedKeys.v19166, maskMove235), (EN.Certificate.SharedKeys.v26340,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 123), mark53, mark123, template277, [
       (EN.Certificate.SharedKeys.v19169, maskMove235), (EN.Certificate.SharedKeys.v26343,
       maskMove980)]⟩,
     ⟨(blockIndex 53), (blockIndex 124), mark53, mark124, template278, [
       (EN.Certificate.SharedKeys.v19308, maskMove238), (EN.Certificate.SharedKeys.v26394,
       maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 125), mark53, mark125, template278, [
       (EN.Certificate.SharedKeys.v19295, maskMove238), (EN.Certificate.SharedKeys.v26385,
       maskMove984)]⟩,
     ⟨(blockIndex 53), (blockIndex 126), mark53, mark126, template278, [
       (EN.Certificate.SharedKeys.v19302, maskMove238), (EN.Certificate.SharedKeys.v26395,
       maskMove984)]⟩,
     ⟨(blockIndex 53), (blockIndex 127), mark53, mark127, template278, [
       (EN.Certificate.SharedKeys.v19311, maskMove238), (EN.Certificate.SharedKeys.v26397,
       maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 128), mark53, mark128, template278, [
       (EN.Certificate.SharedKeys.v19309, maskMove238), (EN.Certificate.SharedKeys.v26384,
       maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 129), mark53, mark129, template278, [
       (EN.Certificate.SharedKeys.v19312, maskMove238), (EN.Certificate.SharedKeys.v26401,
       maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 130), mark53, mark130, template278, [
       (EN.Certificate.SharedKeys.v19315, maskMove238), (EN.Certificate.SharedKeys.v26403,
       maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 131), mark53, mark131, template278, [
       (EN.Certificate.SharedKeys.v19313, maskMove238), (EN.Certificate.SharedKeys.v26398,
       maskMove983)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9376
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9408


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 132), mark53, mark132, template278, [
      (EN.Certificate.SharedKeys.v19316, maskMove238), (EN.Certificate.SharedKeys.v26399,
      maskMove983)]⟩,
     ⟨(blockIndex 53), (blockIndex 133), mark53, mark133, template279, [
       (EN.Certificate.SharedKeys.v23021, maskMove248), (EN.Certificate.SharedKeys.v27196,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 134), mark53, mark134, template279, [
       (EN.Certificate.SharedKeys.v23011, maskMove248), (EN.Certificate.SharedKeys.v27197,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 135), mark53, mark135, template279, [
       (EN.Certificate.SharedKeys.v23022, maskMove248), (EN.Certificate.SharedKeys.v27199,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 136), mark53, mark136, template279, [
       (EN.Certificate.SharedKeys.v23024, maskMove248), (EN.Certificate.SharedKeys.v27200,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 137), mark53, mark137, template279, [
       (EN.Certificate.SharedKeys.v23025, maskMove248), (EN.Certificate.SharedKeys.v27205,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 138), mark53, mark138, template279, [
       (EN.Certificate.SharedKeys.v23029, maskMove248), (EN.Certificate.SharedKeys.v27206,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 139), mark53, mark139, template279, [
       (EN.Certificate.SharedKeys.v23028, maskMove248), (EN.Certificate.SharedKeys.v27201,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 140), mark53, mark140, template279, [
       (EN.Certificate.SharedKeys.v23026, maskMove248), (EN.Certificate.SharedKeys.v27202,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 141), mark53, mark141, template279, [
       (EN.Certificate.SharedKeys.v23030, maskMove248), (EN.Certificate.SharedKeys.v27204,
       maskMove995)]⟩,
     ⟨(blockIndex 53), (blockIndex 142), mark53, mark142, template280, [
       (EN.Certificate.SharedKeys.v23127, maskMove251), (EN.Certificate.SharedKeys.v27247,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 143), mark53, mark143, template280, [
       (EN.Certificate.SharedKeys.v23119, maskMove251), (EN.Certificate.SharedKeys.v27248,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 144), mark53, mark144, template280, [
       (EN.Certificate.SharedKeys.v23129, maskMove251), (EN.Certificate.SharedKeys.v27250,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 145), mark53, mark145, template280, [
       (EN.Certificate.SharedKeys.v23131, maskMove251), (EN.Certificate.SharedKeys.v27251,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 146), mark53, mark146, template280, [
       (EN.Certificate.SharedKeys.v23128, maskMove251), (EN.Certificate.SharedKeys.v27240,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 147), mark53, mark147, template280, [
       (EN.Certificate.SharedKeys.v23132, maskMove251), (EN.Certificate.SharedKeys.v27256,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 148), mark53, mark148, template280, [
       (EN.Certificate.SharedKeys.v23136, maskMove251), (EN.Certificate.SharedKeys.v27257,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 149), mark53, mark149, template280, [
       (EN.Certificate.SharedKeys.v23135, maskMove251), (EN.Certificate.SharedKeys.v27252,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 150), mark53, mark150, template280, [
       (EN.Certificate.SharedKeys.v23133, maskMove251), (EN.Certificate.SharedKeys.v27253,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 151), mark53, mark151, template280, [
       (EN.Certificate.SharedKeys.v23137, maskMove251), (EN.Certificate.SharedKeys.v27255,
       maskMove998)]⟩,
     ⟨(blockIndex 53), (blockIndex 152), mark53, mark152, template281, [
       (EN.Certificate.SharedKeys.v05687, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 153), mark53, mark153, template282, [
       (EN.Certificate.SharedKeys.v24516, maskMove331), (EN.Certificate.SharedKeys.v27635,
       maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 154), mark53, mark154, template281, [
       (EN.Certificate.SharedKeys.v05694, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 155), mark53, mark155, template282, [
       (EN.Certificate.SharedKeys.v24517, maskMove331), (EN.Certificate.SharedKeys.v27637,
       maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 156), mark53, mark156, template281, [
       (EN.Certificate.SharedKeys.v05706, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 157), mark53, mark157, template282, [
       (EN.Certificate.SharedKeys.v24520, maskMove331), (EN.Certificate.SharedKeys.v27639,
       maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 158), mark53, mark158, template281, [
       (EN.Certificate.SharedKeys.v05713, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 159), mark53, mark159, template282, [
       (EN.Certificate.SharedKeys.v24518, maskMove331), (EN.Certificate.SharedKeys.v27638,
       maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 160), mark53, mark160, template281, [
       (EN.Certificate.SharedKeys.v05720, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 161), mark53, mark161, template282, [
       (EN.Certificate.SharedKeys.v24521, maskMove331), (EN.Certificate.SharedKeys.v27640,
       maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 162), mark53, mark162, template281, [
       (EN.Certificate.SharedKeys.v05727, maskMove17)]⟩,
     ⟨(blockIndex 53), (blockIndex 163), mark53, mark163, template282, [
       (EN.Certificate.SharedKeys.v24522, maskMove331), (EN.Certificate.SharedKeys.v27641,
       maskMove1081)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9408
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9440


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 164), mark53, mark164, template282, [
      (EN.Certificate.SharedKeys.v24524, maskMove331), (EN.Certificate.SharedKeys.v27643,
      maskMove1081)]⟩,
     ⟨(blockIndex 53), (blockIndex 165), mark53, mark165, template283, [
       (EN.Certificate.SharedKeys.v24599, maskMove335), (EN.Certificate.SharedKeys.v27690,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 166), mark53, mark166, template283, [
       (EN.Certificate.SharedKeys.v24600, maskMove335), (EN.Certificate.SharedKeys.v27693,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 167), mark53, mark167, template283, [
       (EN.Certificate.SharedKeys.v24603, maskMove335), (EN.Certificate.SharedKeys.v27695,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 168), mark53, mark168, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove335), (EN.Certificate.SharedKeys.v27694,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 169), mark53, mark169, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove336), (EN.Certificate.SharedKeys.v27691,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 170), mark53, mark170, template283, [
       (EN.Certificate.SharedKeys.v24604, maskMove335), (EN.Certificate.SharedKeys.v27696,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 171), mark53, mark171, template283, [
       (EN.Certificate.SharedKeys.v24605, maskMove335), (EN.Certificate.SharedKeys.v27697,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 172), mark53, mark172, template283, [
       (EN.Certificate.SharedKeys.v24607, maskMove335), (EN.Certificate.SharedKeys.v27699,
       maskMove1083)]⟩,
     ⟨(blockIndex 53), (blockIndex 173), mark53, mark173, template284, [
       (EN.Certificate.SharedKeys.v24931, maskMove350), (EN.Certificate.SharedKeys.v27965,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 174), mark53, mark174, template284, [
       (EN.Certificate.SharedKeys.v24932, maskMove350), (EN.Certificate.SharedKeys.v27967,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 175), mark53, mark175, template284, [
       (EN.Certificate.SharedKeys.v24935, maskMove350), (EN.Certificate.SharedKeys.v27969,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 176), mark53, mark176, template284, [
       (EN.Certificate.SharedKeys.v24933, maskMove350), (EN.Certificate.SharedKeys.v27968,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 177), mark53, mark177, template284, [
       (EN.Certificate.SharedKeys.v24936, maskMove350), (EN.Certificate.SharedKeys.v27971,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 178), mark53, mark178, template284, [
       (EN.Certificate.SharedKeys.v24938, maskMove350), (EN.Certificate.SharedKeys.v27972,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 179), mark53, mark179, template284, [
       (EN.Certificate.SharedKeys.v24937, maskMove350), (EN.Certificate.SharedKeys.v27970,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 180), mark53, mark180, template284, [
       (EN.Certificate.SharedKeys.v24940, maskMove350), (EN.Certificate.SharedKeys.v27974,
       maskMove1090)]⟩,
     ⟨(blockIndex 53), (blockIndex 181), mark53, mark181, template285, [
       (EN.Certificate.SharedKeys.v25017, maskMove352), (EN.Certificate.SharedKeys.v28031,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 182), mark53, mark182, template285, [
       (EN.Certificate.SharedKeys.v25018, maskMove352), (EN.Certificate.SharedKeys.v28034,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 183), mark53, mark183, template285, [
       (EN.Certificate.SharedKeys.v25020, maskMove352), (EN.Certificate.SharedKeys.v28036,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 184), mark53, mark184, template285, [
       (EN.Certificate.SharedKeys.v25019, maskMove352), (EN.Certificate.SharedKeys.v28035,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 185), mark53, mark185, template285, [
       (EN.Certificate.SharedKeys.v25018, maskMove353), (EN.Certificate.SharedKeys.v28032,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 186), mark53, mark186, template285, [
       (EN.Certificate.SharedKeys.v25021, maskMove352), (EN.Certificate.SharedKeys.v28038,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 187), mark53, mark187, template285, [
       (EN.Certificate.SharedKeys.v25022, maskMove352), (EN.Certificate.SharedKeys.v28039,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 188), mark53, mark188, template285, [
       (EN.Certificate.SharedKeys.v25021, maskMove353), (EN.Certificate.SharedKeys.v28037,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 189), mark53, mark189, template285, [
       (EN.Certificate.SharedKeys.v25023, maskMove353), (EN.Certificate.SharedKeys.v28041,
       maskMove1092)]⟩,
     ⟨(blockIndex 53), (blockIndex 190), mark53, mark190, template286, [
       (EN.Certificate.SharedKeys.v24941, maskMove382), (EN.Certificate.SharedKeys.v28775,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 191), mark53, mark191, template286, [
       (EN.Certificate.SharedKeys.v24932, maskMove382), (EN.Certificate.SharedKeys.v28776,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 192), mark53, mark192, template286, [
       (EN.Certificate.SharedKeys.v24943, maskMove382), (EN.Certificate.SharedKeys.v28778,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 193), mark53, mark193, template286, [
       (EN.Certificate.SharedKeys.v24942, maskMove382), (EN.Certificate.SharedKeys.v28779,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 194), mark53, mark194, template286, [
       (EN.Certificate.SharedKeys.v24945, maskMove382), (EN.Certificate.SharedKeys.v28783,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 195), mark53, mark195, template286, [
       (EN.Certificate.SharedKeys.v24948, maskMove382), (EN.Certificate.SharedKeys.v28784,
       maskMove1131)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9440
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9472


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 196), mark53, mark196, template286, [
      (EN.Certificate.SharedKeys.v24946, maskMove382), (EN.Certificate.SharedKeys.v28780,
      maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 197), mark53, mark197, template286, [
       (EN.Certificate.SharedKeys.v24949, maskMove382), (EN.Certificate.SharedKeys.v28782,
       maskMove1131)]⟩,
     ⟨(blockIndex 53), (blockIndex 198), mark53, mark198, template287, [
       (EN.Certificate.SharedKeys.v25024, maskMove385), (EN.Certificate.SharedKeys.v28853,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 199), mark53, mark199, template287, [
       (EN.Certificate.SharedKeys.v25018, maskMove385), (EN.Certificate.SharedKeys.v28854,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 200), mark53, mark200, template287, [
       (EN.Certificate.SharedKeys.v25027, maskMove385), (EN.Certificate.SharedKeys.v28856,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 201), mark53, mark201, template287, [
       (EN.Certificate.SharedKeys.v25026, maskMove385), (EN.Certificate.SharedKeys.v28857,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 202), mark53, mark202, template287, [
       (EN.Certificate.SharedKeys.v25025, maskMove385), (EN.Certificate.SharedKeys.v28842,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 203), mark53, mark203, template287, [
       (EN.Certificate.SharedKeys.v25029, maskMove385), (EN.Certificate.SharedKeys.v28861,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 204), mark53, mark204, template287, [
       (EN.Certificate.SharedKeys.v25032, maskMove385), (EN.Certificate.SharedKeys.v28862,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 205), mark53, mark205, template287, [
       (EN.Certificate.SharedKeys.v25030, maskMove385), (EN.Certificate.SharedKeys.v28858,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 206), mark53, mark206, template287, [
       (EN.Certificate.SharedKeys.v25033, maskMove385), (EN.Certificate.SharedKeys.v28860,
       maskMove1133)]⟩,
     ⟨(blockIndex 53), (blockIndex 207), mark53, mark207, template288, [
       (EN.Certificate.SharedKeys.v27336, maskMove393), (EN.Certificate.SharedKeys.v29491,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 208), mark53, mark208, template288, [
       (EN.Certificate.SharedKeys.v27337, maskMove393), (EN.Certificate.SharedKeys.v29492,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 209), mark53, mark209, template288, [
       (EN.Certificate.SharedKeys.v27340, maskMove393), (EN.Certificate.SharedKeys.v29494,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 210), mark53, mark210, template288, [
       (EN.Certificate.SharedKeys.v27338, maskMove393), (EN.Certificate.SharedKeys.v29495,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 211), mark53, mark211, template288, [
       (EN.Certificate.SharedKeys.v27341, maskMove393), (EN.Certificate.SharedKeys.v29500,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 212), mark53, mark212, template288, [
       (EN.Certificate.SharedKeys.v27343, maskMove393), (EN.Certificate.SharedKeys.v29501,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 213), mark53, mark213, template288, [
       (EN.Certificate.SharedKeys.v27342, maskMove393), (EN.Certificate.SharedKeys.v29496,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 214), mark53, mark214, template288, [
       (EN.Certificate.SharedKeys.v27344, maskMove393), (EN.Certificate.SharedKeys.v29497,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 215), mark53, mark215, template288, [
       (EN.Certificate.SharedKeys.v27346, maskMove393), (EN.Certificate.SharedKeys.v29499,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 216), mark53, mark216, template289, [
       (EN.Certificate.SharedKeys.v27374, maskMove397), (EN.Certificate.SharedKeys.v29582,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 217), mark53, mark217, template289, [
       (EN.Certificate.SharedKeys.v27375, maskMove397), (EN.Certificate.SharedKeys.v29583,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 218), mark53, mark218, template289, [
       (EN.Certificate.SharedKeys.v27377, maskMove397), (EN.Certificate.SharedKeys.v29585,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 219), mark53, mark219, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove397), (EN.Certificate.SharedKeys.v29586,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 220), mark53, mark220, template289, [
       (EN.Certificate.SharedKeys.v27375, maskMove398), (EN.Certificate.SharedKeys.v29570,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 221), mark53, mark221, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove397), (EN.Certificate.SharedKeys.v29591,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 222), mark53, mark222, template289, [
       (EN.Certificate.SharedKeys.v27379, maskMove397), (EN.Certificate.SharedKeys.v29592,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 223), mark53, mark223, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove398), (EN.Certificate.SharedKeys.v29587,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 224), mark53, mark224, template289, [
       (EN.Certificate.SharedKeys.v27380, maskMove397), (EN.Certificate.SharedKeys.v29588,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 225), mark53, mark225, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove398), (EN.Certificate.SharedKeys.v29590,
       maskMove1148)]⟩,
     ⟨(blockIndex 53), (blockIndex 226), mark53, mark226, template290, [
       (EN.Certificate.SharedKeys.v27654, maskMove503), (EN.Certificate.SharedKeys.v29820,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 227), mark53, mark227, template290, [
       (EN.Certificate.SharedKeys.v27637, maskMove503), (EN.Certificate.SharedKeys.v29821,
       maskMove1247)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9472
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9504


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 228), mark53, mark228, template290, [
      (EN.Certificate.SharedKeys.v27646, maskMove503), (EN.Certificate.SharedKeys.v29823,
      maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 229), mark53, mark229, template290, [
       (EN.Certificate.SharedKeys.v27655, maskMove503), (EN.Certificate.SharedKeys.v29824,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 230), mark53, mark230, template290, [
       (EN.Certificate.SharedKeys.v27657, maskMove503), (EN.Certificate.SharedKeys.v29828,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 231), mark53, mark231, template290, [
       (EN.Certificate.SharedKeys.v27661, maskMove503), (EN.Certificate.SharedKeys.v29829,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 232), mark53, mark232, template290, [
       (EN.Certificate.SharedKeys.v27659, maskMove503), (EN.Certificate.SharedKeys.v29826,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 233), mark53, mark233, template290, [
       (EN.Certificate.SharedKeys.v27660, maskMove503), (EN.Certificate.SharedKeys.v29827,
       maskMove1247)]⟩,
     ⟨(blockIndex 53), (blockIndex 234), mark53, mark234, template291, [
       (EN.Certificate.SharedKeys.v27701, maskMove505), (EN.Certificate.SharedKeys.v29866,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 235), mark53, mark235, template291, [
       (EN.Certificate.SharedKeys.v27693, maskMove506), (EN.Certificate.SharedKeys.v29867,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 236), mark53, mark236, template291, [
       (EN.Certificate.SharedKeys.v27702, maskMove506), (EN.Certificate.SharedKeys.v29869,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 237), mark53, mark237, template291, [
       (EN.Certificate.SharedKeys.v27704, maskMove505), (EN.Certificate.SharedKeys.v29870,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 238), mark53, mark238, template291, [
       (EN.Certificate.SharedKeys.v27692, maskMove505), (EN.Certificate.SharedKeys.v29859,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 239), mark53, mark239, template291, [
       (EN.Certificate.SharedKeys.v27707, maskMove505), (EN.Certificate.SharedKeys.v29874,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 240), mark53, mark240, template291, [
       (EN.Certificate.SharedKeys.v27709, maskMove505), (EN.Certificate.SharedKeys.v29875,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 241), mark53, mark241, template291, [
       (EN.Certificate.SharedKeys.v27705, maskMove505), (EN.Certificate.SharedKeys.v29872,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 242), mark53, mark242, template291, [
       (EN.Certificate.SharedKeys.v27706, maskMove505), (EN.Certificate.SharedKeys.v29873,
       maskMove1250)]⟩,
     ⟨(blockIndex 53), (blockIndex 243), mark53, mark243, template292, [
       (EN.Certificate.SharedKeys.v28786, maskMove514), (EN.Certificate.SharedKeys.v30067,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 244), mark53, mark244, template292, [
       (EN.Certificate.SharedKeys.v28776, maskMove514), (EN.Certificate.SharedKeys.v30068,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 245), mark53, mark245, template292, [
       (EN.Certificate.SharedKeys.v28787, maskMove514), (EN.Certificate.SharedKeys.v30070,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 246), mark53, mark246, template292, [
       (EN.Certificate.SharedKeys.v28789, maskMove514), (EN.Certificate.SharedKeys.v30071,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 247), mark53, mark247, template292, [
       (EN.Certificate.SharedKeys.v28793, maskMove514), (EN.Certificate.SharedKeys.v30076,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 248), mark53, mark248, template292, [
       (EN.Certificate.SharedKeys.v28795, maskMove514), (EN.Certificate.SharedKeys.v30077,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 249), mark53, mark249, template292, [
       (EN.Certificate.SharedKeys.v28790, maskMove514), (EN.Certificate.SharedKeys.v30072,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 250), mark53, mark250, template292, [
       (EN.Certificate.SharedKeys.v28791, maskMove514), (EN.Certificate.SharedKeys.v30074,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 251), mark53, mark251, template292, [
       (EN.Certificate.SharedKeys.v28792, maskMove514), (EN.Certificate.SharedKeys.v30075,
       maskMove1257)]⟩,
     ⟨(blockIndex 53), (blockIndex 252), mark53, mark252, template293, [
       (EN.Certificate.SharedKeys.v28864, maskMove516), (EN.Certificate.SharedKeys.v30158,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 253), mark53, mark253, template293, [
       (EN.Certificate.SharedKeys.v28854, maskMove516), (EN.Certificate.SharedKeys.v30159,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 254), mark53, mark254, template293, [
       (EN.Certificate.SharedKeys.v28865, maskMove516), (EN.Certificate.SharedKeys.v30161,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 255), mark53, mark255, template293, [
       (EN.Certificate.SharedKeys.v28867, maskMove516), (EN.Certificate.SharedKeys.v30162,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 256), mark53, mark256, template293, [
       (EN.Certificate.SharedKeys.v28843, maskMove516), (EN.Certificate.SharedKeys.v30146,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 257), mark53, mark257, template293, [
       (EN.Certificate.SharedKeys.v28871, maskMove516), (EN.Certificate.SharedKeys.v30167,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 258), mark53, mark258, template293, [
       (EN.Certificate.SharedKeys.v28873, maskMove516), (EN.Certificate.SharedKeys.v30168,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 259), mark53, mark259, template293, [
       (EN.Certificate.SharedKeys.v28868, maskMove516), (EN.Certificate.SharedKeys.v30163,
       maskMove1259)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9504
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9536


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 260), mark53, mark260, template293, [
      (EN.Certificate.SharedKeys.v28869, maskMove516), (EN.Certificate.SharedKeys.v30165,
      maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 261), mark53, mark261, template293, [
       (EN.Certificate.SharedKeys.v28870, maskMove516), (EN.Certificate.SharedKeys.v30166,
       maskMove1259)]⟩,
     ⟨(blockIndex 53), (blockIndex 262), mark53, mark262, template294, [
       (EN.Certificate.SharedKeys.v27986, maskMove552), (EN.Certificate.SharedKeys.v30079,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 263), mark53, mark263, template294, [
       (EN.Certificate.SharedKeys.v27967, maskMove552), (EN.Certificate.SharedKeys.v30068,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 264), mark53, mark264, template294, [
       (EN.Certificate.SharedKeys.v27977, maskMove552), (EN.Certificate.SharedKeys.v30080,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 265), mark53, mark265, template294, [
       (EN.Certificate.SharedKeys.v27987, maskMove552), (EN.Certificate.SharedKeys.v30082,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 266), mark53, mark266, template294, [
       (EN.Certificate.SharedKeys.v27990, maskMove552), (EN.Certificate.SharedKeys.v30087,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 267), mark53, mark267, template294, [
       (EN.Certificate.SharedKeys.v27994, maskMove552), (EN.Certificate.SharedKeys.v30089,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 268), mark53, mark268, template294, [
       (EN.Certificate.SharedKeys.v27989, maskMove552), (EN.Certificate.SharedKeys.v30083,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 269), mark53, mark269, template294, [
       (EN.Certificate.SharedKeys.v27992, maskMove552), (EN.Certificate.SharedKeys.v30084,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 270), mark53, mark270, template294, [
       (EN.Certificate.SharedKeys.v27993, maskMove552), (EN.Certificate.SharedKeys.v30086,
       maskMove1321)]⟩,
     ⟨(blockIndex 53), (blockIndex 271), mark53, mark271, template295, [
       (EN.Certificate.SharedKeys.v28043, maskMove554), (EN.Certificate.SharedKeys.v30170,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 272), mark53, mark272, template295, [
       (EN.Certificate.SharedKeys.v28034, maskMove555), (EN.Certificate.SharedKeys.v30159,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 273), mark53, mark273, template295, [
       (EN.Certificate.SharedKeys.v28044, maskMove555), (EN.Certificate.SharedKeys.v30171,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 274), mark53, mark274, template295, [
       (EN.Certificate.SharedKeys.v28046, maskMove554), (EN.Certificate.SharedKeys.v30173,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 275), mark53, mark275, template295, [
       (EN.Certificate.SharedKeys.v28033, maskMove554), (EN.Certificate.SharedKeys.v30147,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 276), mark53, mark276, template295, [
       (EN.Certificate.SharedKeys.v28050, maskMove554), (EN.Certificate.SharedKeys.v30178,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 277), mark53, mark277, template295, [
       (EN.Certificate.SharedKeys.v28052, maskMove554), (EN.Certificate.SharedKeys.v30180,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 278), mark53, mark278, template295, [
       (EN.Certificate.SharedKeys.v28047, maskMove554), (EN.Certificate.SharedKeys.v30174,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 279), mark53, mark279, template295, [
       (EN.Certificate.SharedKeys.v28048, maskMove554), (EN.Certificate.SharedKeys.v30175,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 280), mark53, mark280, template295, [
       (EN.Certificate.SharedKeys.v28049, maskMove554), (EN.Certificate.SharedKeys.v30177,
       maskMove1323)]⟩,
     ⟨(blockIndex 53), (blockIndex 281), mark53, mark281, template296, [
       (EN.Certificate.SharedKeys.v29503, maskMove562), (EN.Certificate.SharedKeys.v30236,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 282), mark53, mark282, template296, [
       (EN.Certificate.SharedKeys.v29492, maskMove562), (EN.Certificate.SharedKeys.v30237,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 283), mark53, mark283, template296, [
       (EN.Certificate.SharedKeys.v29504, maskMove562), (EN.Certificate.SharedKeys.v30239,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 284), mark53, mark284, template296, [
       (EN.Certificate.SharedKeys.v29506, maskMove562), (EN.Certificate.SharedKeys.v30240,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 285), mark53, mark285, template296, [
       (EN.Certificate.SharedKeys.v29511, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 286), mark53, mark286, template296, [
       (EN.Certificate.SharedKeys.v29513, maskMove562), (EN.Certificate.SharedKeys.v30247,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 287), mark53, mark287, template296, [
       (EN.Certificate.SharedKeys.v29508, maskMove562), (EN.Certificate.SharedKeys.v30241,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 288), mark53, mark288, template296, [
       (EN.Certificate.SharedKeys.v29507, maskMove562), (EN.Certificate.SharedKeys.v30242,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 289), mark53, mark289, template296, [
       (EN.Certificate.SharedKeys.v29509, maskMove562), (EN.Certificate.SharedKeys.v30244,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 290), mark53, mark290, template296, [
       (EN.Certificate.SharedKeys.v29510, maskMove562), (EN.Certificate.SharedKeys.v30245,
       maskMove1331)]⟩,
     ⟨(blockIndex 53), (blockIndex 291), mark53, mark291, template297, [
       (EN.Certificate.SharedKeys.v29594, maskMove565), (EN.Certificate.SharedKeys.v30272,
       maskMove1336)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9536
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9568


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 292), mark53, mark292, template297, [
      (EN.Certificate.SharedKeys.v29583, maskMove565), (EN.Certificate.SharedKeys.v30273,
      maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 293), mark53, mark293, template297, [
       (EN.Certificate.SharedKeys.v29595, maskMove565), (EN.Certificate.SharedKeys.v30275,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 294), mark53, mark294, template297, [
       (EN.Certificate.SharedKeys.v29597, maskMove565), (EN.Certificate.SharedKeys.v30276,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 295), mark53, mark295, template297, [
       (EN.Certificate.SharedKeys.v29571, maskMove565), (EN.Certificate.SharedKeys.v30267,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 296), mark53, mark296, template297, [
       (EN.Certificate.SharedKeys.v29602, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 297), mark53, mark297, template297, [
       (EN.Certificate.SharedKeys.v29604, maskMove565), (EN.Certificate.SharedKeys.v30283,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 298), mark53, mark298, template297, [
       (EN.Certificate.SharedKeys.v29599, maskMove565), (EN.Certificate.SharedKeys.v30277,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 299), mark53, mark299, template297, [
       (EN.Certificate.SharedKeys.v29598, maskMove565), (EN.Certificate.SharedKeys.v30278,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 300), mark53, mark300, template297, [
       (EN.Certificate.SharedKeys.v29600, maskMove565), (EN.Certificate.SharedKeys.v30280,
       maskMove1336)]⟩,
     ⟨(blockIndex 53), (blockIndex 301), mark53, mark301, template297, [
       (EN.Certificate.SharedKeys.v29601, maskMove565), (EN.Certificate.SharedKeys.v30281,
       maskMove1336)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), mark54, mark54, template271, [
       (EN.Certificate.SharedKeys.v17197, maskMove142), (EN.Certificate.SharedKeys.v22444,
       maskMove886)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), mark54, mark55, template271, [
       (EN.Certificate.SharedKeys.v17199, maskMove142), (EN.Certificate.SharedKeys.v22446,
       maskMove886)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), mark54, mark56, template271, [
       (EN.Certificate.SharedKeys.v17201, maskMove142), (EN.Certificate.SharedKeys.v22447,
       maskMove886)]⟩,
     ⟨(blockIndex 54), (blockIndex 57), mark54, mark57, template271, [
       (EN.Certificate.SharedKeys.v17200, maskMove143), (EN.Certificate.SharedKeys.v22445,
       maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 58), mark54, mark58, template271, [
       (EN.Certificate.SharedKeys.v17202, maskMove142), (EN.Certificate.SharedKeys.v22448,
       maskMove886)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), mark54, mark59, template271, [
       (EN.Certificate.SharedKeys.v17204, maskMove142), (EN.Certificate.SharedKeys.v22449,
       maskMove886)]⟩,
     ⟨(blockIndex 54), (blockIndex 60), mark54, mark60, template271, [
       (EN.Certificate.SharedKeys.v17203, maskMove143), (EN.Certificate.SharedKeys.v22450,
       maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), mark54, mark61, template272, [
       (EN.Certificate.SharedKeys.v18679, maskMove146), (EN.Certificate.SharedKeys.v23011,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), mark54, mark62, template272, [
       (EN.Certificate.SharedKeys.v18678, maskMove147), (EN.Certificate.SharedKeys.v23021,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), mark54, mark63, template272, [
       (EN.Certificate.SharedKeys.v18680, maskMove147), (EN.Certificate.SharedKeys.v23023,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), mark54, mark64, template272, [
       (EN.Certificate.SharedKeys.v18682, maskMove147), (EN.Certificate.SharedKeys.v23024,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 65), mark54, mark65, template272, [
       (EN.Certificate.SharedKeys.v18683, maskMove147), (EN.Certificate.SharedKeys.v23025,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 66), mark54, mark66, template272, [
       (EN.Certificate.SharedKeys.v18687, maskMove147), (EN.Certificate.SharedKeys.v23027,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), mark54, mark67, template272, [
       (EN.Certificate.SharedKeys.v18686, maskMove147), (EN.Certificate.SharedKeys.v23026,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 68), mark54, mark68, template272, [
       (EN.Certificate.SharedKeys.v18684, maskMove147), (EN.Certificate.SharedKeys.v23028,
       maskMove889)]⟩,
     ⟨(blockIndex 54), (blockIndex 69), mark54, mark69, template273, [
       (EN.Certificate.SharedKeys.v18792, maskMove149), (EN.Certificate.SharedKeys.v23119,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 70), mark54, mark70, template273, [
       (EN.Certificate.SharedKeys.v18791, maskMove150), (EN.Certificate.SharedKeys.v23127,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), mark54, mark71, template273, [
       (EN.Certificate.SharedKeys.v18794, maskMove150), (EN.Certificate.SharedKeys.v23130,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 72), mark54, mark72, template273, [
       (EN.Certificate.SharedKeys.v18796, maskMove150), (EN.Certificate.SharedKeys.v23131,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), mark54, mark73, template273, [
       (EN.Certificate.SharedKeys.v18793, maskMove150), (EN.Certificate.SharedKeys.v23128,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), mark54, mark74, template273, [
       (EN.Certificate.SharedKeys.v18797, maskMove150), (EN.Certificate.SharedKeys.v23132,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 75), mark54, mark75, template273, [
       (EN.Certificate.SharedKeys.v18801, maskMove150), (EN.Certificate.SharedKeys.v23134,
       maskMove892)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9568
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9600


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 76), mark54, mark76, template273, [
      (EN.Certificate.SharedKeys.v18800, maskMove150), (EN.Certificate.SharedKeys.v23133,
      maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), mark54, mark77, template273, [
       (EN.Certificate.SharedKeys.v18798, maskMove150), (EN.Certificate.SharedKeys.v23135,
       maskMove892)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), mark54, mark92, template274, [
       (EN.Certificate.SharedKeys.v18343, maskMove178), (EN.Certificate.SharedKeys.v25726,
       maskMove929)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), mark54, mark93, template274, [
       (EN.Certificate.SharedKeys.v18344, maskMove178), (EN.Certificate.SharedKeys.v25727,
       maskMove930)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), mark54, mark94, template274, [
       (EN.Certificate.SharedKeys.v18348, maskMove178), (EN.Certificate.SharedKeys.v25729,
       maskMove929)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), mark54, mark95, template274, [
       (EN.Certificate.SharedKeys.v18346, maskMove178), (EN.Certificate.SharedKeys.v25727,
       maskMove927)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), mark54, mark96, template274, [
       (EN.Certificate.SharedKeys.v18349, maskMove178), (EN.Certificate.SharedKeys.v25730,
       maskMove927)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), mark54, mark97, template274, [
       (EN.Certificate.SharedKeys.v18351, maskMove178), (EN.Certificate.SharedKeys.v25732,
       maskMove929)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), mark54, mark98, template274, [
       (EN.Certificate.SharedKeys.v18352, maskMove178), (EN.Certificate.SharedKeys.v25731,
       maskMove929)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), mark54, mark99, template275, [
       (EN.Certificate.SharedKeys.v22272, maskMove181), (EN.Certificate.SharedKeys.v26318,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 100), mark54, mark100, template275, [
       (EN.Certificate.SharedKeys.v22271, maskMove181), (EN.Certificate.SharedKeys.v26337,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 101), mark54, mark101, template275, [
       (EN.Certificate.SharedKeys.v22273, maskMove181), (EN.Certificate.SharedKeys.v26338,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 102), mark54, mark102, template275, [
       (EN.Certificate.SharedKeys.v22275, maskMove181), (EN.Certificate.SharedKeys.v26339,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 103), mark54, mark103, template275, [
       (EN.Certificate.SharedKeys.v22276, maskMove181), (EN.Certificate.SharedKeys.v26341,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 104), mark54, mark104, template275, [
       (EN.Certificate.SharedKeys.v22278, maskMove181), (EN.Certificate.SharedKeys.v26342,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 105), mark54, mark105, template275, [
       (EN.Certificate.SharedKeys.v22279, maskMove181), (EN.Certificate.SharedKeys.v26340,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 106), mark54, mark106, template275, [
       (EN.Certificate.SharedKeys.v22280, maskMove181), (EN.Certificate.SharedKeys.v26344,
       maskMove932)]⟩,
     ⟨(blockIndex 54), (blockIndex 107), mark54, mark107, template276, [
       (EN.Certificate.SharedKeys.v22436, maskMove184), (EN.Certificate.SharedKeys.v26385,
       maskMove934)]⟩,
     ⟨(blockIndex 54), (blockIndex 108), mark54, mark108, template276, [
       (EN.Certificate.SharedKeys.v22435, maskMove184), (EN.Certificate.SharedKeys.v26394,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 109), mark54, mark109, template276, [
       (EN.Certificate.SharedKeys.v22437, maskMove184), (EN.Certificate.SharedKeys.v26396,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 110), mark54, mark110, template276, [
       (EN.Certificate.SharedKeys.v22439, maskMove184), (EN.Certificate.SharedKeys.v26397,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 111), mark54, mark111, template276, [
       (EN.Certificate.SharedKeys.v22437, maskMove185), (EN.Certificate.SharedKeys.v26384,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 112), mark54, mark112, template276, [
       (EN.Certificate.SharedKeys.v22440, maskMove184), (EN.Certificate.SharedKeys.v26401,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 113), mark54, mark113, template276, [
       (EN.Certificate.SharedKeys.v22442, maskMove184), (EN.Certificate.SharedKeys.v26402,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 114), mark54, mark114, template276, [
       (EN.Certificate.SharedKeys.v22442, maskMove185), (EN.Certificate.SharedKeys.v26398,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 115), mark54, mark115, template276, [
       (EN.Certificate.SharedKeys.v22443, maskMove184), (EN.Certificate.SharedKeys.v26400,
       maskMove935)]⟩,
     ⟨(blockIndex 54), (blockIndex 116), mark54, mark116, template277, [
       (EN.Certificate.SharedKeys.v19145, maskMove235), (EN.Certificate.SharedKeys.v26318,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), mark54, mark117, template277, [
       (EN.Certificate.SharedKeys.v19143, maskMove235), (EN.Certificate.SharedKeys.v26316,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), mark54, mark118, template277, [
       (EN.Certificate.SharedKeys.v19144, maskMove235), (EN.Certificate.SharedKeys.v26317,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), mark54, mark119, template277, [
       (EN.Certificate.SharedKeys.v19147, maskMove235), (EN.Certificate.SharedKeys.v26320,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 120), mark54, mark120, template277, [
       (EN.Certificate.SharedKeys.v19148, maskMove235), (EN.Certificate.SharedKeys.v26322,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 121), mark54, mark121, template277, [
       (EN.Certificate.SharedKeys.v19151, maskMove235), (EN.Certificate.SharedKeys.v26326,
       maskMove980)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9600
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9632


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 122), mark54, mark122, template277, [
      (EN.Certificate.SharedKeys.v19149, maskMove235), (EN.Certificate.SharedKeys.v26321,
      maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), mark54, mark123, template277, [
       (EN.Certificate.SharedKeys.v19152, maskMove235), (EN.Certificate.SharedKeys.v26324,
       maskMove980)]⟩,
     ⟨(blockIndex 54), (blockIndex 124), mark54, mark124, template278, [
       (EN.Certificate.SharedKeys.v19295, maskMove238), (EN.Certificate.SharedKeys.v26385,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 125), mark54, mark125, template278, [
       (EN.Certificate.SharedKeys.v19293, maskMove238), (EN.Certificate.SharedKeys.v26382,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 126), mark54, mark126, template278, [
       (EN.Certificate.SharedKeys.v19294, maskMove238), (EN.Certificate.SharedKeys.v26384,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 127), mark54, mark127, template278, [
       (EN.Certificate.SharedKeys.v19297, maskMove238), (EN.Certificate.SharedKeys.v26387,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 128), mark54, mark128, template278, [
       (EN.Certificate.SharedKeys.v19295, maskMove239), (EN.Certificate.SharedKeys.v26383,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 129), mark54, mark129, template278, [
       (EN.Certificate.SharedKeys.v19298, maskMove238), (EN.Certificate.SharedKeys.v26389,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 130), mark54, mark130, template278, [
       (EN.Certificate.SharedKeys.v19300, maskMove238), (EN.Certificate.SharedKeys.v26393,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 131), mark54, mark131, template278, [
       (EN.Certificate.SharedKeys.v19298, maskMove239), (EN.Certificate.SharedKeys.v26388,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 132), mark54, mark132, template278, [
       (EN.Certificate.SharedKeys.v19300, maskMove239), (EN.Certificate.SharedKeys.v26391,
       maskMove984)]⟩,
     ⟨(blockIndex 54), (blockIndex 133), mark54, mark133, template279, [
       (EN.Certificate.SharedKeys.v23011, maskMove248), (EN.Certificate.SharedKeys.v27197,
       maskMove995)]⟩,
     ⟨(blockIndex 54), (blockIndex 134), mark54, mark134, template279, [
       (EN.Certificate.SharedKeys.v23010, maskMove248), (EN.Certificate.SharedKeys.v27196,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 135), mark54, mark135, template279, [
       (EN.Certificate.SharedKeys.v23012, maskMove248), (EN.Certificate.SharedKeys.v27198,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 136), mark54, mark136, template279, [
       (EN.Certificate.SharedKeys.v23014, maskMove248), (EN.Certificate.SharedKeys.v27200,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 137), mark54, mark137, template279, [
       (EN.Certificate.SharedKeys.v23015, maskMove248), (EN.Certificate.SharedKeys.v27205,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 138), mark54, mark138, template279, [
       (EN.Certificate.SharedKeys.v23019, maskMove248), (EN.Certificate.SharedKeys.v27207,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 139), mark54, mark139, template279, [
       (EN.Certificate.SharedKeys.v23018, maskMove248), (EN.Certificate.SharedKeys.v27202,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 140), mark54, mark140, template279, [
       (EN.Certificate.SharedKeys.v23016, maskMove248), (EN.Certificate.SharedKeys.v27201,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 141), mark54, mark141, template279, [
       (EN.Certificate.SharedKeys.v23020, maskMove248), (EN.Certificate.SharedKeys.v27203,
       maskMove996)]⟩,
     ⟨(blockIndex 54), (blockIndex 142), mark54, mark142, template280, [
       (EN.Certificate.SharedKeys.v23119, maskMove251), (EN.Certificate.SharedKeys.v27248,
       maskMove998)]⟩,
     ⟨(blockIndex 54), (blockIndex 143), mark54, mark143, template280, [
       (EN.Certificate.SharedKeys.v23118, maskMove251), (EN.Certificate.SharedKeys.v27247,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 144), mark54, mark144, template280, [
       (EN.Certificate.SharedKeys.v23120, maskMove251), (EN.Certificate.SharedKeys.v27249,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 145), mark54, mark145, template280, [
       (EN.Certificate.SharedKeys.v23122, maskMove251), (EN.Certificate.SharedKeys.v27251,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 146), mark54, mark146, template280, [
       (EN.Certificate.SharedKeys.v23119, maskMove252), (EN.Certificate.SharedKeys.v27240,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 147), mark54, mark147, template280, [
       (EN.Certificate.SharedKeys.v23123, maskMove251), (EN.Certificate.SharedKeys.v27256,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 148), mark54, mark148, template280, [
       (EN.Certificate.SharedKeys.v23126, maskMove251), (EN.Certificate.SharedKeys.v27258,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 149), mark54, mark149, template280, [
       (EN.Certificate.SharedKeys.v23125, maskMove251), (EN.Certificate.SharedKeys.v27253,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 150), mark54, mark150, template280, [
       (EN.Certificate.SharedKeys.v23123, maskMove252), (EN.Certificate.SharedKeys.v27252,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 151), mark54, mark151, template280, [
       (EN.Certificate.SharedKeys.v23126, maskMove252), (EN.Certificate.SharedKeys.v27254,
       maskMove999)]⟩,
     ⟨(blockIndex 54), (blockIndex 152), mark54, mark152, template281, [
       (EN.Certificate.SharedKeys.v05694, maskMove17)]⟩,
     ⟨(blockIndex 54), (blockIndex 153), mark54, mark153, template282, [
       (EN.Certificate.SharedKeys.v24517, maskMove331), (EN.Certificate.SharedKeys.v27637,
       maskMove1081)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9632
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9664


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 154), mark54, mark154, template281, [
      (EN.Certificate.SharedKeys.v05687, maskMove18)]⟩,
     ⟨(blockIndex 54), (blockIndex 155), mark54, mark155, template282, [
       (EN.Certificate.SharedKeys.v24516, maskMove332), (EN.Certificate.SharedKeys.v27654,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 156), mark54, mark156, template281, [
       (EN.Certificate.SharedKeys.v05699, maskMove18)]⟩,
     ⟨(blockIndex 54), (blockIndex 157), mark54, mark157, template282, [
       (EN.Certificate.SharedKeys.v24519, maskMove332), (EN.Certificate.SharedKeys.v27656,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 158), mark54, mark158, template281, [
       (EN.Certificate.SharedKeys.v05713, maskMove18)]⟩,
     ⟨(blockIndex 54), (blockIndex 159), mark54, mark159, template282, [
       (EN.Certificate.SharedKeys.v24518, maskMove332), (EN.Certificate.SharedKeys.v27655,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 160), mark54, mark160, template281, [
       (EN.Certificate.SharedKeys.v05720, maskMove18)]⟩,
     ⟨(blockIndex 54), (blockIndex 161), mark54, mark161, template282, [
       (EN.Certificate.SharedKeys.v24521, maskMove332), (EN.Certificate.SharedKeys.v27657,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 162), mark54, mark162, template281, [
       (EN.Certificate.SharedKeys.v05734, maskMove18)]⟩,
     ⟨(blockIndex 54), (blockIndex 163), mark54, mark163, template282, [
       (EN.Certificate.SharedKeys.v24523, maskMove332), (EN.Certificate.SharedKeys.v27658,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 164), mark54, mark164, template282, [
       (EN.Certificate.SharedKeys.v24524, maskMove332), (EN.Certificate.SharedKeys.v27660,
       maskMove1081)]⟩,
     ⟨(blockIndex 54), (blockIndex 165), mark54, mark165, template283, [
       (EN.Certificate.SharedKeys.v24600, maskMove335), (EN.Certificate.SharedKeys.v27693,
       maskMove1083)]⟩,
     ⟨(blockIndex 54), (blockIndex 166), mark54, mark166, template283, [
       (EN.Certificate.SharedKeys.v24599, maskMove337), (EN.Certificate.SharedKeys.v27701,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 167), mark54, mark167, template283, [
       (EN.Certificate.SharedKeys.v24602, maskMove337), (EN.Certificate.SharedKeys.v27703,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 168), mark54, mark168, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove337), (EN.Certificate.SharedKeys.v27704,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 169), mark54, mark169, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove338), (EN.Certificate.SharedKeys.v27692,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 170), mark54, mark170, template283, [
       (EN.Certificate.SharedKeys.v24604, maskMove337), (EN.Certificate.SharedKeys.v27707,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 171), mark54, mark171, template283, [
       (EN.Certificate.SharedKeys.v24606, maskMove337), (EN.Certificate.SharedKeys.v27708,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 172), mark54, mark172, template283, [
       (EN.Certificate.SharedKeys.v24607, maskMove337), (EN.Certificate.SharedKeys.v27706,
       maskMove1084)]⟩,
     ⟨(blockIndex 54), (blockIndex 173), mark54, mark173, template284, [
       (EN.Certificate.SharedKeys.v24932, maskMove350), (EN.Certificate.SharedKeys.v27967,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 174), mark54, mark174, template284, [
       (EN.Certificate.SharedKeys.v24941, maskMove350), (EN.Certificate.SharedKeys.v27986,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 175), mark54, mark175, template284, [
       (EN.Certificate.SharedKeys.v24944, maskMove350), (EN.Certificate.SharedKeys.v27988,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 176), mark54, mark176, template284, [
       (EN.Certificate.SharedKeys.v24942, maskMove350), (EN.Certificate.SharedKeys.v27987,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 177), mark54, mark177, template284, [
       (EN.Certificate.SharedKeys.v24945, maskMove350), (EN.Certificate.SharedKeys.v27990,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 178), mark54, mark178, template284, [
       (EN.Certificate.SharedKeys.v24947, maskMove350), (EN.Certificate.SharedKeys.v27991,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 179), mark54, mark179, template284, [
       (EN.Certificate.SharedKeys.v24946, maskMove350), (EN.Certificate.SharedKeys.v27989,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 180), mark54, mark180, template284, [
       (EN.Certificate.SharedKeys.v24949, maskMove350), (EN.Certificate.SharedKeys.v27993,
       maskMove1090)]⟩,
     ⟨(blockIndex 54), (blockIndex 181), mark54, mark181, template285, [
       (EN.Certificate.SharedKeys.v25018, maskMove352), (EN.Certificate.SharedKeys.v28034,
       maskMove1092)]⟩,
     ⟨(blockIndex 54), (blockIndex 182), mark54, mark182, template285, [
       (EN.Certificate.SharedKeys.v25024, maskMove352), (EN.Certificate.SharedKeys.v28043,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 183), mark54, mark183, template285, [
       (EN.Certificate.SharedKeys.v25028, maskMove352), (EN.Certificate.SharedKeys.v28045,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 184), mark54, mark184, template285, [
       (EN.Certificate.SharedKeys.v25026, maskMove352), (EN.Certificate.SharedKeys.v28046,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 185), mark54, mark185, template285, [
       (EN.Certificate.SharedKeys.v25025, maskMove352), (EN.Certificate.SharedKeys.v28033,
       maskMove1093)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9664
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9696


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 186), mark54, mark186, template285, [
      (EN.Certificate.SharedKeys.v25029, maskMove352), (EN.Certificate.SharedKeys.v28050,
      maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 187), mark54, mark187, template285, [
       (EN.Certificate.SharedKeys.v25031, maskMove352), (EN.Certificate.SharedKeys.v28051,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 188), mark54, mark188, template285, [
       (EN.Certificate.SharedKeys.v25030, maskMove352), (EN.Certificate.SharedKeys.v28047,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 189), mark54, mark189, template285, [
       (EN.Certificate.SharedKeys.v25033, maskMove352), (EN.Certificate.SharedKeys.v28049,
       maskMove1093)]⟩,
     ⟨(blockIndex 54), (blockIndex 190), mark54, mark190, template286, [
       (EN.Certificate.SharedKeys.v24932, maskMove382), (EN.Certificate.SharedKeys.v28776,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 191), mark54, mark191, template286, [
       (EN.Certificate.SharedKeys.v24931, maskMove382), (EN.Certificate.SharedKeys.v28786,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 192), mark54, mark192, template286, [
       (EN.Certificate.SharedKeys.v24934, maskMove382), (EN.Certificate.SharedKeys.v28788,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 193), mark54, mark193, template286, [
       (EN.Certificate.SharedKeys.v24933, maskMove382), (EN.Certificate.SharedKeys.v28789,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 194), mark54, mark194, template286, [
       (EN.Certificate.SharedKeys.v24936, maskMove382), (EN.Certificate.SharedKeys.v28793,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 195), mark54, mark195, template286, [
       (EN.Certificate.SharedKeys.v24939, maskMove382), (EN.Certificate.SharedKeys.v28794,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 196), mark54, mark196, template286, [
       (EN.Certificate.SharedKeys.v24937, maskMove382), (EN.Certificate.SharedKeys.v28790,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 197), mark54, mark197, template286, [
       (EN.Certificate.SharedKeys.v24940, maskMove382), (EN.Certificate.SharedKeys.v28792,
       maskMove1131)]⟩,
     ⟨(blockIndex 54), (blockIndex 198), mark54, mark198, template287, [
       (EN.Certificate.SharedKeys.v25018, maskMove385), (EN.Certificate.SharedKeys.v28854,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 199), mark54, mark199, template287, [
       (EN.Certificate.SharedKeys.v25017, maskMove385), (EN.Certificate.SharedKeys.v28864,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 200), mark54, mark200, template287, [
       (EN.Certificate.SharedKeys.v25019, maskMove386), (EN.Certificate.SharedKeys.v28866,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 201), mark54, mark201, template287, [
       (EN.Certificate.SharedKeys.v25019, maskMove385), (EN.Certificate.SharedKeys.v28867,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 202), mark54, mark202, template287, [
       (EN.Certificate.SharedKeys.v25018, maskMove386), (EN.Certificate.SharedKeys.v28843,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 203), mark54, mark203, template287, [
       (EN.Certificate.SharedKeys.v25021, maskMove385), (EN.Certificate.SharedKeys.v28871,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), mark54, mark204, template287, [
       (EN.Certificate.SharedKeys.v25023, maskMove385), (EN.Certificate.SharedKeys.v28872,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 205), mark54, mark205, template287, [
       (EN.Certificate.SharedKeys.v25021, maskMove386), (EN.Certificate.SharedKeys.v28868,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), mark54, mark206, template287, [
       (EN.Certificate.SharedKeys.v25023, maskMove386), (EN.Certificate.SharedKeys.v28870,
       maskMove1133)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), mark54, mark207, template288, [
       (EN.Certificate.SharedKeys.v27337, maskMove393), (EN.Certificate.SharedKeys.v29492,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), mark54, mark208, template288, [
       (EN.Certificate.SharedKeys.v27336, maskMove394), (EN.Certificate.SharedKeys.v29503,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 209), mark54, mark209, template288, [
       (EN.Certificate.SharedKeys.v27339, maskMove394), (EN.Certificate.SharedKeys.v29505,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 210), mark54, mark210, template288, [
       (EN.Certificate.SharedKeys.v27338, maskMove394), (EN.Certificate.SharedKeys.v29506,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 211), mark54, mark211, template288, [
       (EN.Certificate.SharedKeys.v27341, maskMove394), (EN.Certificate.SharedKeys.v29511,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), mark54, mark212, template288, [
       (EN.Certificate.SharedKeys.v27345, maskMove394), (EN.Certificate.SharedKeys.v29512,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 213), mark54, mark213, template288, [
       (EN.Certificate.SharedKeys.v27344, maskMove394), (EN.Certificate.SharedKeys.v29507,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), mark54, mark214, template288, [
       (EN.Certificate.SharedKeys.v27342, maskMove394), (EN.Certificate.SharedKeys.v29508,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), mark54, mark215, template288, [
       (EN.Certificate.SharedKeys.v27346, maskMove394), (EN.Certificate.SharedKeys.v29510,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), mark54, mark216, template289, [
       (EN.Certificate.SharedKeys.v27375, maskMove397), (EN.Certificate.SharedKeys.v29583,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), mark54, mark217, template289, [
       (EN.Certificate.SharedKeys.v27374, maskMove399), (EN.Certificate.SharedKeys.v29594,
       maskMove1148)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9696
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9728


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 218), mark54, mark218, template289, [
      (EN.Certificate.SharedKeys.v27376, maskMove401), (EN.Certificate.SharedKeys.v29596,
      maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), mark54, mark219, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove399), (EN.Certificate.SharedKeys.v29597,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), mark54, mark220, template289, [
       (EN.Certificate.SharedKeys.v27375, maskMove402), (EN.Certificate.SharedKeys.v29571,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 221), mark54, mark221, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove399), (EN.Certificate.SharedKeys.v29602,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), mark54, mark222, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove399), (EN.Certificate.SharedKeys.v29603,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 223), mark54, mark223, template289, [
       (EN.Certificate.SharedKeys.v27380, maskMove399), (EN.Certificate.SharedKeys.v29598,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), mark54, mark224, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove401), (EN.Certificate.SharedKeys.v29599,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), mark54, mark225, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove401), (EN.Certificate.SharedKeys.v29601,
       maskMove1148)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), mark54, mark226, template290, [
       (EN.Certificate.SharedKeys.v27637, maskMove503), (EN.Certificate.SharedKeys.v29821,
       maskMove1247)]⟩,
     ⟨(blockIndex 54), (blockIndex 227), mark54, mark227, template290, [
       (EN.Certificate.SharedKeys.v27635, maskMove503), (EN.Certificate.SharedKeys.v29820,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 228), mark54, mark228, template290, [
       (EN.Certificate.SharedKeys.v27636, maskMove503), (EN.Certificate.SharedKeys.v29822,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 229), mark54, mark229, template290, [
       (EN.Certificate.SharedKeys.v27638, maskMove503), (EN.Certificate.SharedKeys.v29824,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 230), mark54, mark230, template290, [
       (EN.Certificate.SharedKeys.v27640, maskMove503), (EN.Certificate.SharedKeys.v29828,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 231), mark54, mark231, template290, [
       (EN.Certificate.SharedKeys.v27644, maskMove503), (EN.Certificate.SharedKeys.v29830,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 232), mark54, mark232, template290, [
       (EN.Certificate.SharedKeys.v27642, maskMove503), (EN.Certificate.SharedKeys.v29825,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 233), mark54, mark233, template290, [
       (EN.Certificate.SharedKeys.v27643, maskMove503), (EN.Certificate.SharedKeys.v29827,
       maskMove1248)]⟩,
     ⟨(blockIndex 54), (blockIndex 234), mark54, mark234, template291, [
       (EN.Certificate.SharedKeys.v27693, maskMove506), (EN.Certificate.SharedKeys.v29867,
       maskMove1250)]⟩,
     ⟨(blockIndex 54), (blockIndex 235), mark54, mark235, template291, [
       (EN.Certificate.SharedKeys.v27690, maskMove506), (EN.Certificate.SharedKeys.v29866,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 236), mark54, mark236, template291, [
       (EN.Certificate.SharedKeys.v27692, maskMove506), (EN.Certificate.SharedKeys.v29868,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 237), mark54, mark237, template291, [
       (EN.Certificate.SharedKeys.v27694, maskMove506), (EN.Certificate.SharedKeys.v29870,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 238), mark54, mark238, template291, [
       (EN.Certificate.SharedKeys.v27691, maskMove506), (EN.Certificate.SharedKeys.v29859,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 239), mark54, mark239, template291, [
       (EN.Certificate.SharedKeys.v27696, maskMove506), (EN.Certificate.SharedKeys.v29874,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 240), mark54, mark240, template291, [
       (EN.Certificate.SharedKeys.v27700, maskMove506), (EN.Certificate.SharedKeys.v29876,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 241), mark54, mark241, template291, [
       (EN.Certificate.SharedKeys.v27698, maskMove506), (EN.Certificate.SharedKeys.v29871,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 242), mark54, mark242, template291, [
       (EN.Certificate.SharedKeys.v27699, maskMove506), (EN.Certificate.SharedKeys.v29873,
       maskMove1251)]⟩,
     ⟨(blockIndex 54), (blockIndex 243), mark54, mark243, template292, [
       (EN.Certificate.SharedKeys.v28776, maskMove514), (EN.Certificate.SharedKeys.v30068,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 244), mark54, mark244, template292, [
       (EN.Certificate.SharedKeys.v28775, maskMove514), (EN.Certificate.SharedKeys.v30079,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 245), mark54, mark245, template292, [
       (EN.Certificate.SharedKeys.v28777, maskMove514), (EN.Certificate.SharedKeys.v30081,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 246), mark54, mark246, template292, [
       (EN.Certificate.SharedKeys.v28779, maskMove514), (EN.Certificate.SharedKeys.v30082,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 247), mark54, mark247, template292, [
       (EN.Certificate.SharedKeys.v28783, maskMove514), (EN.Certificate.SharedKeys.v30087,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 248), mark54, mark248, template292, [
       (EN.Certificate.SharedKeys.v28785, maskMove514), (EN.Certificate.SharedKeys.v30088,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 249), mark54, mark249, template292, [
       (EN.Certificate.SharedKeys.v28780, maskMove514), (EN.Certificate.SharedKeys.v30083,
       maskMove1257)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9728
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9760


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 250), mark54, mark250, template292, [
      (EN.Certificate.SharedKeys.v28781, maskMove514), (EN.Certificate.SharedKeys.v30085,
      maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 251), mark54, mark251, template292, [
       (EN.Certificate.SharedKeys.v28782, maskMove514), (EN.Certificate.SharedKeys.v30086,
       maskMove1257)]⟩,
     ⟨(blockIndex 54), (blockIndex 252), mark54, mark252, template293, [
       (EN.Certificate.SharedKeys.v28854, maskMove516), (EN.Certificate.SharedKeys.v30159,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 253), mark54, mark253, template293, [
       (EN.Certificate.SharedKeys.v28853, maskMove516), (EN.Certificate.SharedKeys.v30170,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 254), mark54, mark254, template293, [
       (EN.Certificate.SharedKeys.v28855, maskMove516), (EN.Certificate.SharedKeys.v30172,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 255), mark54, mark255, template293, [
       (EN.Certificate.SharedKeys.v28857, maskMove516), (EN.Certificate.SharedKeys.v30173,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 256), mark54, mark256, template293, [
       (EN.Certificate.SharedKeys.v28842, maskMove516), (EN.Certificate.SharedKeys.v30147,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 257), mark54, mark257, template293, [
       (EN.Certificate.SharedKeys.v28861, maskMove516), (EN.Certificate.SharedKeys.v30178,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 258), mark54, mark258, template293, [
       (EN.Certificate.SharedKeys.v28863, maskMove516), (EN.Certificate.SharedKeys.v30179,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 259), mark54, mark259, template293, [
       (EN.Certificate.SharedKeys.v28858, maskMove516), (EN.Certificate.SharedKeys.v30174,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 260), mark54, mark260, template293, [
       (EN.Certificate.SharedKeys.v28859, maskMove516), (EN.Certificate.SharedKeys.v30176,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 261), mark54, mark261, template293, [
       (EN.Certificate.SharedKeys.v28860, maskMove516), (EN.Certificate.SharedKeys.v30177,
       maskMove1259)]⟩,
     ⟨(blockIndex 54), (blockIndex 262), mark54, mark262, template294, [
       (EN.Certificate.SharedKeys.v27967, maskMove552), (EN.Certificate.SharedKeys.v30068,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 263), mark54, mark263, template294, [
       (EN.Certificate.SharedKeys.v27965, maskMove552), (EN.Certificate.SharedKeys.v30067,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 264), mark54, mark264, template294, [
       (EN.Certificate.SharedKeys.v27966, maskMove552), (EN.Certificate.SharedKeys.v30069,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 265), mark54, mark265, template294, [
       (EN.Certificate.SharedKeys.v27968, maskMove552), (EN.Certificate.SharedKeys.v30071,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 266), mark54, mark266, template294, [
       (EN.Certificate.SharedKeys.v27971, maskMove552), (EN.Certificate.SharedKeys.v30076,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 267), mark54, mark267, template294, [
       (EN.Certificate.SharedKeys.v27975, maskMove552), (EN.Certificate.SharedKeys.v30078,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 268), mark54, mark268, template294, [
       (EN.Certificate.SharedKeys.v27970, maskMove552), (EN.Certificate.SharedKeys.v30072,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 269), mark54, mark269, template294, [
       (EN.Certificate.SharedKeys.v27973, maskMove552), (EN.Certificate.SharedKeys.v30073,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 270), mark54, mark270, template294, [
       (EN.Certificate.SharedKeys.v27974, maskMove552), (EN.Certificate.SharedKeys.v30075,
       maskMove1321)]⟩,
     ⟨(blockIndex 54), (blockIndex 271), mark54, mark271, template295, [
       (EN.Certificate.SharedKeys.v28034, maskMove555), (EN.Certificate.SharedKeys.v30159,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 272), mark54, mark272, template295, [
       (EN.Certificate.SharedKeys.v28031, maskMove555), (EN.Certificate.SharedKeys.v30158,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 273), mark54, mark273, template295, [
       (EN.Certificate.SharedKeys.v28033, maskMove555), (EN.Certificate.SharedKeys.v30160,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 274), mark54, mark274, template295, [
       (EN.Certificate.SharedKeys.v28035, maskMove555), (EN.Certificate.SharedKeys.v30162,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 275), mark54, mark275, template295, [
       (EN.Certificate.SharedKeys.v28032, maskMove555), (EN.Certificate.SharedKeys.v30146,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 276), mark54, mark276, template295, [
       (EN.Certificate.SharedKeys.v28038, maskMove555), (EN.Certificate.SharedKeys.v30167,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 277), mark54, mark277, template295, [
       (EN.Certificate.SharedKeys.v28042, maskMove555), (EN.Certificate.SharedKeys.v30169,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 278), mark54, mark278, template295, [
       (EN.Certificate.SharedKeys.v28037, maskMove555), (EN.Certificate.SharedKeys.v30163,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 279), mark54, mark279, template295, [
       (EN.Certificate.SharedKeys.v28040, maskMove555), (EN.Certificate.SharedKeys.v30164,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 280), mark54, mark280, template295, [
       (EN.Certificate.SharedKeys.v28041, maskMove555), (EN.Certificate.SharedKeys.v30166,
       maskMove1323)]⟩,
     ⟨(blockIndex 54), (blockIndex 281), mark54, mark281, template296, [
       (EN.Certificate.SharedKeys.v29492, maskMove562), (EN.Certificate.SharedKeys.v30237,
       maskMove1331)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9760
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9792


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 282), mark54, mark282, template296, [
      (EN.Certificate.SharedKeys.v29491, maskMove562), (EN.Certificate.SharedKeys.v30236,
      maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 283), mark54, mark283, template296, [
       (EN.Certificate.SharedKeys.v29493, maskMove562), (EN.Certificate.SharedKeys.v30238,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 284), mark54, mark284, template296, [
       (EN.Certificate.SharedKeys.v29495, maskMove562), (EN.Certificate.SharedKeys.v30240,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 285), mark54, mark285, template296, [
       (EN.Certificate.SharedKeys.v29500, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 286), mark54, mark286, template296, [
       (EN.Certificate.SharedKeys.v29502, maskMove562), (EN.Certificate.SharedKeys.v30248,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 287), mark54, mark287, template296, [
       (EN.Certificate.SharedKeys.v29497, maskMove562), (EN.Certificate.SharedKeys.v30242,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 288), mark54, mark288, template296, [
       (EN.Certificate.SharedKeys.v29496, maskMove562), (EN.Certificate.SharedKeys.v30241,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 289), mark54, mark289, template296, [
       (EN.Certificate.SharedKeys.v29498, maskMove562), (EN.Certificate.SharedKeys.v30243,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 290), mark54, mark290, template296, [
       (EN.Certificate.SharedKeys.v29499, maskMove562), (EN.Certificate.SharedKeys.v30245,
       maskMove1332)]⟩,
     ⟨(blockIndex 54), (blockIndex 291), mark54, mark291, template297, [
       (EN.Certificate.SharedKeys.v29583, maskMove565), (EN.Certificate.SharedKeys.v30273,
       maskMove1336)]⟩,
     ⟨(blockIndex 54), (blockIndex 292), mark54, mark292, template297, [
       (EN.Certificate.SharedKeys.v29582, maskMove565), (EN.Certificate.SharedKeys.v30272,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 293), mark54, mark293, template297, [
       (EN.Certificate.SharedKeys.v29584, maskMove565), (EN.Certificate.SharedKeys.v30274,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 294), mark54, mark294, template297, [
       (EN.Certificate.SharedKeys.v29586, maskMove565), (EN.Certificate.SharedKeys.v30276,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 295), mark54, mark295, template297, [
       (EN.Certificate.SharedKeys.v29570, maskMove565), (EN.Certificate.SharedKeys.v30267,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 296), mark54, mark296, template297, [
       (EN.Certificate.SharedKeys.v29591, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 297), mark54, mark297, template297, [
       (EN.Certificate.SharedKeys.v29593, maskMove565), (EN.Certificate.SharedKeys.v30284,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 298), mark54, mark298, template297, [
       (EN.Certificate.SharedKeys.v29588, maskMove565), (EN.Certificate.SharedKeys.v30278,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 299), mark54, mark299, template297, [
       (EN.Certificate.SharedKeys.v29587, maskMove565), (EN.Certificate.SharedKeys.v30277,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 300), mark54, mark300, template297, [
       (EN.Certificate.SharedKeys.v29589, maskMove565), (EN.Certificate.SharedKeys.v30279,
       maskMove1337)]⟩,
     ⟨(blockIndex 54), (blockIndex 301), mark54, mark301, template297, [
       (EN.Certificate.SharedKeys.v29590, maskMove565), (EN.Certificate.SharedKeys.v30281,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 55), mark55, mark55, template271, [
       (EN.Certificate.SharedKeys.v17212, maskMove142), (EN.Certificate.SharedKeys.v22461,
       maskMove886)]⟩,
     ⟨(blockIndex 55), (blockIndex 56), mark55, mark56, template271, [
       (EN.Certificate.SharedKeys.v17214, maskMove142), (EN.Certificate.SharedKeys.v22462,
       maskMove886)]⟩,
     ⟨(blockIndex 55), (blockIndex 57), mark55, mark57, template271, [
       (EN.Certificate.SharedKeys.v17213, maskMove143), (EN.Certificate.SharedKeys.v22454,
       maskMove887)]⟩,
     ⟨(blockIndex 55), (blockIndex 58), mark55, mark58, template271, [
       (EN.Certificate.SharedKeys.v17215, maskMove142), (EN.Certificate.SharedKeys.v22463,
       maskMove886)]⟩,
     ⟨(blockIndex 55), (blockIndex 59), mark55, mark59, template271, [
       (EN.Certificate.SharedKeys.v17217, maskMove142), (EN.Certificate.SharedKeys.v22464,
       maskMove886)]⟩,
     ⟨(blockIndex 55), (blockIndex 60), mark55, mark60, template271, [
       (EN.Certificate.SharedKeys.v17216, maskMove143), (EN.Certificate.SharedKeys.v22465,
       maskMove887)]⟩,
     ⟨(blockIndex 55), (blockIndex 61), mark55, mark61, template272, [
       (EN.Certificate.SharedKeys.v18681, maskMove146), (EN.Certificate.SharedKeys.v23013,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 62), mark55, mark62, template272, [
       (EN.Certificate.SharedKeys.v18680, maskMove147), (EN.Certificate.SharedKeys.v23023,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 63), mark55, mark63, template272, [
       (EN.Certificate.SharedKeys.v18688, maskMove147), (EN.Certificate.SharedKeys.v23040,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 64), mark55, mark64, template272, [
       (EN.Certificate.SharedKeys.v18690, maskMove147), (EN.Certificate.SharedKeys.v23041,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 65), mark55, mark65, template272, [
       (EN.Certificate.SharedKeys.v18691, maskMove147), (EN.Certificate.SharedKeys.v23042,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 66), mark55, mark66, template272, [
       (EN.Certificate.SharedKeys.v18695, maskMove147), (EN.Certificate.SharedKeys.v23044,
       maskMove889)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9792
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9824


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 67), mark55, mark67, template272, [
      (EN.Certificate.SharedKeys.v18694, maskMove147), (EN.Certificate.SharedKeys.v23043,
      maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 68), mark55, mark68, template272, [
       (EN.Certificate.SharedKeys.v18692, maskMove147), (EN.Certificate.SharedKeys.v23045,
       maskMove889)]⟩,
     ⟨(blockIndex 55), (blockIndex 69), mark55, mark69, template273, [
       (EN.Certificate.SharedKeys.v18795, maskMove149), (EN.Certificate.SharedKeys.v23121,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 70), mark55, mark70, template273, [
       (EN.Certificate.SharedKeys.v18794, maskMove150), (EN.Certificate.SharedKeys.v23130,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 71), mark55, mark71, template273, [
       (EN.Certificate.SharedKeys.v18808, maskMove150), (EN.Certificate.SharedKeys.v23145,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 72), mark55, mark72, template273, [
       (EN.Certificate.SharedKeys.v18810, maskMove150), (EN.Certificate.SharedKeys.v23146,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 73), mark55, mark73, template273, [
       (EN.Certificate.SharedKeys.v18803, maskMove150), (EN.Certificate.SharedKeys.v23130,
       maskMove893)]⟩,
     ⟨(blockIndex 55), (blockIndex 74), mark55, mark74, template273, [
       (EN.Certificate.SharedKeys.v18811, maskMove150), (EN.Certificate.SharedKeys.v23147,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 75), mark55, mark75, template273, [
       (EN.Certificate.SharedKeys.v18815, maskMove150), (EN.Certificate.SharedKeys.v23148,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 76), mark55, mark76, template273, [
       (EN.Certificate.SharedKeys.v18814, maskMove150), (EN.Certificate.SharedKeys.v23147,
       maskMove893)]⟩,
     ⟨(blockIndex 55), (blockIndex 77), mark55, mark77, template273, [
       (EN.Certificate.SharedKeys.v18812, maskMove150), (EN.Certificate.SharedKeys.v23149,
       maskMove892)]⟩,
     ⟨(blockIndex 55), (blockIndex 92), mark55, mark92, template274, [
       (EN.Certificate.SharedKeys.v18344, maskMove178), (EN.Certificate.SharedKeys.v25727,
       maskMove930)]⟩,
     ⟨(blockIndex 55), (blockIndex 94), mark55, mark94, template274, [
       (EN.Certificate.SharedKeys.v18348, maskMove179), (EN.Certificate.SharedKeys.v25729,
       maskMove928)]⟩,
     ⟨(blockIndex 55), (blockIndex 95), mark55, mark95, template274, [
       (EN.Certificate.SharedKeys.v18347, maskMove179), (EN.Certificate.SharedKeys.v25728,
       maskMove930)]⟩,
     ⟨(blockIndex 55), (blockIndex 96), mark55, mark96, template274, [
       (EN.Certificate.SharedKeys.v18351, maskMove179), (EN.Certificate.SharedKeys.v25732,
       maskMove930)]⟩,
     ⟨(blockIndex 55), (blockIndex 97), mark55, mark97, template274, [
       (EN.Certificate.SharedKeys.v18349, maskMove179), (EN.Certificate.SharedKeys.v25730,
       maskMove928)]⟩,
     ⟨(blockIndex 55), (blockIndex 98), mark55, mark98, template274, [
       (EN.Certificate.SharedKeys.v18350, maskMove179), (EN.Certificate.SharedKeys.v25730,
       maskMove930)]⟩,
     ⟨(blockIndex 55), (blockIndex 99), mark55, mark99, template275, [
       (EN.Certificate.SharedKeys.v22282, maskMove181), (EN.Certificate.SharedKeys.v26319,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 100), mark55, mark100, template275, [
       (EN.Certificate.SharedKeys.v22273, maskMove181), (EN.Certificate.SharedKeys.v26338,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 101), mark55, mark101, template275, [
       (EN.Certificate.SharedKeys.v22290, maskMove181), (EN.Certificate.SharedKeys.v26346,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 102), mark55, mark102, template275, [
       (EN.Certificate.SharedKeys.v22292, maskMove181), (EN.Certificate.SharedKeys.v26347,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 103), mark55, mark103, template275, [
       (EN.Certificate.SharedKeys.v22293, maskMove181), (EN.Certificate.SharedKeys.v26349,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 104), mark55, mark104, template275, [
       (EN.Certificate.SharedKeys.v22295, maskMove181), (EN.Certificate.SharedKeys.v26350,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 105), mark55, mark105, template275, [
       (EN.Certificate.SharedKeys.v22296, maskMove181), (EN.Certificate.SharedKeys.v26348,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 106), mark55, mark106, template275, [
       (EN.Certificate.SharedKeys.v22297, maskMove181), (EN.Certificate.SharedKeys.v26352,
       maskMove932)]⟩,
     ⟨(blockIndex 55), (blockIndex 107), mark55, mark107, template276, [
       (EN.Certificate.SharedKeys.v22445, maskMove184), (EN.Certificate.SharedKeys.v26386,
       maskMove934)]⟩,
     ⟨(blockIndex 55), (blockIndex 108), mark55, mark108, template276, [
       (EN.Certificate.SharedKeys.v22437, maskMove184), (EN.Certificate.SharedKeys.v26396,
       maskMove935)]⟩,
     ⟨(blockIndex 55), (blockIndex 109), mark55, mark109, template276, [
       (EN.Certificate.SharedKeys.v22452, maskMove184), (EN.Certificate.SharedKeys.v26404,
       maskMove934)]⟩,
     ⟨(blockIndex 55), (blockIndex 110), mark55, mark110, template276, [
       (EN.Certificate.SharedKeys.v22455, maskMove184), (EN.Certificate.SharedKeys.v26405,
       maskMove934)]⟩,
     ⟨(blockIndex 55), (blockIndex 111), mark55, mark111, template276, [
       (EN.Certificate.SharedKeys.v22453, maskMove184), (EN.Certificate.SharedKeys.v26386,
       maskMove935)]⟩,
     ⟨(blockIndex 55), (blockIndex 112), mark55, mark112, template276, [
       (EN.Certificate.SharedKeys.v22456, maskMove184), (EN.Certificate.SharedKeys.v26407,
       maskMove934)]⟩,
     ⟨(blockIndex 55), (blockIndex 113), mark55, mark113, template276, [
       (EN.Certificate.SharedKeys.v22458, maskMove184), (EN.Certificate.SharedKeys.v26408,
       maskMove934)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9824
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9856


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 114), mark55, mark114, template276, [
      (EN.Certificate.SharedKeys.v22459, maskMove184), (EN.Certificate.SharedKeys.v26406,
      maskMove934)]⟩,
     ⟨(blockIndex 55), (blockIndex 115), mark55, mark115, template276, [
       (EN.Certificate.SharedKeys.v22460, maskMove184), (EN.Certificate.SharedKeys.v26408,
       maskMove935)]⟩,
     ⟨(blockIndex 55), (blockIndex 116), mark55, mark116, template277, [
       (EN.Certificate.SharedKeys.v19154, maskMove235), (EN.Certificate.SharedKeys.v26328,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 117), mark55, mark117, template277, [
       (EN.Certificate.SharedKeys.v19144, maskMove235), (EN.Certificate.SharedKeys.v26317,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 118), mark55, mark118, template277, [
       (EN.Certificate.SharedKeys.v19153, maskMove235), (EN.Certificate.SharedKeys.v26327,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 119), mark55, mark119, template277, [
       (EN.Certificate.SharedKeys.v19156, maskMove235), (EN.Certificate.SharedKeys.v26330,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 120), mark55, mark120, template277, [
       (EN.Certificate.SharedKeys.v19157, maskMove235), (EN.Certificate.SharedKeys.v26332,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 121), mark55, mark121, template277, [
       (EN.Certificate.SharedKeys.v19160, maskMove235), (EN.Certificate.SharedKeys.v26336,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 122), mark55, mark122, template277, [
       (EN.Certificate.SharedKeys.v19158, maskMove235), (EN.Certificate.SharedKeys.v26331,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 123), mark55, mark123, template277, [
       (EN.Certificate.SharedKeys.v19161, maskMove235), (EN.Certificate.SharedKeys.v26334,
       maskMove980)]⟩,
     ⟨(blockIndex 55), (blockIndex 124), mark55, mark124, template278, [
       (EN.Certificate.SharedKeys.v19302, maskMove238), (EN.Certificate.SharedKeys.v26395,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 125), mark55, mark125, template278, [
       (EN.Certificate.SharedKeys.v19294, maskMove238), (EN.Certificate.SharedKeys.v26384,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 126), mark55, mark126, template278, [
       (EN.Certificate.SharedKeys.v19301, maskMove238), (EN.Certificate.SharedKeys.v26394,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 127), mark55, mark127, template278, [
       (EN.Certificate.SharedKeys.v19304, maskMove238), (EN.Certificate.SharedKeys.v26397,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 128), mark55, mark128, template278, [
       (EN.Certificate.SharedKeys.v19302, maskMove239), (EN.Certificate.SharedKeys.v26385,
       maskMove983)]⟩,
     ⟨(blockIndex 55), (blockIndex 129), mark55, mark129, template278, [
       (EN.Certificate.SharedKeys.v19305, maskMove238), (EN.Certificate.SharedKeys.v26399,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 130), mark55, mark130, template278, [
       (EN.Certificate.SharedKeys.v19307, maskMove238), (EN.Certificate.SharedKeys.v26403,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 131), mark55, mark131, template278, [
       (EN.Certificate.SharedKeys.v19305, maskMove239), (EN.Certificate.SharedKeys.v26398,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 132), mark55, mark132, template278, [
       (EN.Certificate.SharedKeys.v19307, maskMove239), (EN.Certificate.SharedKeys.v26401,
       maskMove984)]⟩,
     ⟨(blockIndex 55), (blockIndex 133), mark55, mark133, template279, [
       (EN.Certificate.SharedKeys.v23022, maskMove248), (EN.Certificate.SharedKeys.v27199,
       maskMove995)]⟩,
     ⟨(blockIndex 55), (blockIndex 134), mark55, mark134, template279, [
       (EN.Certificate.SharedKeys.v23012, maskMove248), (EN.Certificate.SharedKeys.v27198,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 135), mark55, mark135, template279, [
       (EN.Certificate.SharedKeys.v23031, maskMove248), (EN.Certificate.SharedKeys.v27208,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 136), mark55, mark136, template279, [
       (EN.Certificate.SharedKeys.v23033, maskMove248), (EN.Certificate.SharedKeys.v27210,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 137), mark55, mark137, template279, [
       (EN.Certificate.SharedKeys.v23034, maskMove248), (EN.Certificate.SharedKeys.v27215,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 138), mark55, mark138, template279, [
       (EN.Certificate.SharedKeys.v23038, maskMove248), (EN.Certificate.SharedKeys.v27217,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 139), mark55, mark139, template279, [
       (EN.Certificate.SharedKeys.v23037, maskMove248), (EN.Certificate.SharedKeys.v27212,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 140), mark55, mark140, template279, [
       (EN.Certificate.SharedKeys.v23035, maskMove248), (EN.Certificate.SharedKeys.v27211,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 141), mark55, mark141, template279, [
       (EN.Certificate.SharedKeys.v23039, maskMove248), (EN.Certificate.SharedKeys.v27213,
       maskMove996)]⟩,
     ⟨(blockIndex 55), (blockIndex 142), mark55, mark142, template280, [
       (EN.Certificate.SharedKeys.v23129, maskMove251), (EN.Certificate.SharedKeys.v27250,
       maskMove998)]⟩,
     ⟨(blockIndex 55), (blockIndex 143), mark55, mark143, template280, [
       (EN.Certificate.SharedKeys.v23120, maskMove251), (EN.Certificate.SharedKeys.v27249,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 144), mark55, mark144, template280, [
       (EN.Certificate.SharedKeys.v23138, maskMove251), (EN.Certificate.SharedKeys.v27259,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 145), mark55, mark145, template280, [
       (EN.Certificate.SharedKeys.v23140, maskMove251), (EN.Certificate.SharedKeys.v27261,
       maskMove999)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9856
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0093 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9888


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 146), mark55, mark146, template280, [
      (EN.Certificate.SharedKeys.v23129, maskMove252), (EN.Certificate.SharedKeys.v27241,
      maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 147), mark55, mark147, template280, [
       (EN.Certificate.SharedKeys.v23141, maskMove251), (EN.Certificate.SharedKeys.v27266,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 148), mark55, mark148, template280, [
       (EN.Certificate.SharedKeys.v23144, maskMove251), (EN.Certificate.SharedKeys.v27268,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 149), mark55, mark149, template280, [
       (EN.Certificate.SharedKeys.v23143, maskMove251), (EN.Certificate.SharedKeys.v27263,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 150), mark55, mark150, template280, [
       (EN.Certificate.SharedKeys.v23141, maskMove252), (EN.Certificate.SharedKeys.v27262,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 151), mark55, mark151, template280, [
       (EN.Certificate.SharedKeys.v23144, maskMove252), (EN.Certificate.SharedKeys.v27264,
       maskMove999)]⟩,
     ⟨(blockIndex 55), (blockIndex 152), mark55, mark152, template281, [
       (EN.Certificate.SharedKeys.v05706, maskMove17)]⟩,
     ⟨(blockIndex 55), (blockIndex 153), mark55, mark153, template282, [
       (EN.Certificate.SharedKeys.v24520, maskMove331), (EN.Certificate.SharedKeys.v27639,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 154), mark55, mark154, template281, [
       (EN.Certificate.SharedKeys.v05699, maskMove18)]⟩,
     ⟨(blockIndex 55), (blockIndex 155), mark55, mark155, template282, [
       (EN.Certificate.SharedKeys.v24519, maskMove332), (EN.Certificate.SharedKeys.v27656,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 156), mark55, mark156, template281, [
       (EN.Certificate.SharedKeys.v05741, maskMove18)]⟩,
     ⟨(blockIndex 55), (blockIndex 157), mark55, mark157, template282, [
       (EN.Certificate.SharedKeys.v24530, maskMove332), (EN.Certificate.SharedKeys.v27669,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 158), mark55, mark158, template281, [
       (EN.Certificate.SharedKeys.v05753, maskMove18)]⟩,
     ⟨(blockIndex 55), (blockIndex 159), mark55, mark159, template282, [
       (EN.Certificate.SharedKeys.v24526, maskMove332), (EN.Certificate.SharedKeys.v27663,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 160), mark55, mark160, template281, [
       (EN.Certificate.SharedKeys.v05760, maskMove18)]⟩,
     ⟨(blockIndex 55), (blockIndex 161), mark55, mark161, template282, [
       (EN.Certificate.SharedKeys.v24532, maskMove332), (EN.Certificate.SharedKeys.v27670,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 162), mark55, mark162, template281, [
       (EN.Certificate.SharedKeys.v05774, maskMove18)]⟩,
     ⟨(blockIndex 55), (blockIndex 163), mark55, mark163, template282, [
       (EN.Certificate.SharedKeys.v24534, maskMove332), (EN.Certificate.SharedKeys.v27671,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 164), mark55, mark164, template282, [
       (EN.Certificate.SharedKeys.v24535, maskMove332), (EN.Certificate.SharedKeys.v27673,
       maskMove1081)]⟩,
     ⟨(blockIndex 55), (blockIndex 165), mark55, mark165, template283, [
       (EN.Certificate.SharedKeys.v24603, maskMove335), (EN.Certificate.SharedKeys.v27695,
       maskMove1083)]⟩,
     ⟨(blockIndex 55), (blockIndex 166), mark55, mark166, template283, [
       (EN.Certificate.SharedKeys.v24602, maskMove337), (EN.Certificate.SharedKeys.v27703,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 167), mark55, mark167, template283, [
       (EN.Certificate.SharedKeys.v24614, maskMove337), (EN.Certificate.SharedKeys.v27710,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 168), mark55, mark168, template283, [
       (EN.Certificate.SharedKeys.v24610, maskMove337), (EN.Certificate.SharedKeys.v27711,
       maskMove1083)]⟩,
     ⟨(blockIndex 55), (blockIndex 169), mark55, mark169, template283, [
       (EN.Certificate.SharedKeys.v24610, maskMove338), (EN.Certificate.SharedKeys.v27694,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 170), mark55, mark170, template283, [
       (EN.Certificate.SharedKeys.v24616, maskMove337), (EN.Certificate.SharedKeys.v27714,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 171), mark55, mark171, template283, [
       (EN.Certificate.SharedKeys.v24618, maskMove337), (EN.Certificate.SharedKeys.v27715,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 172), mark55, mark172, template283, [
       (EN.Certificate.SharedKeys.v24619, maskMove337), (EN.Certificate.SharedKeys.v27713,
       maskMove1084)]⟩,
     ⟨(blockIndex 55), (blockIndex 173), mark55, mark173, template284, [
       (EN.Certificate.SharedKeys.v24935, maskMove350), (EN.Certificate.SharedKeys.v27969,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 174), mark55, mark174, template284, [
       (EN.Certificate.SharedKeys.v24944, maskMove350), (EN.Certificate.SharedKeys.v27988,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 175), mark55, mark175, template284, [
       (EN.Certificate.SharedKeys.v24965, maskMove350), (EN.Certificate.SharedKeys.v28003,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 176), mark55, mark176, template284, [
       (EN.Certificate.SharedKeys.v24952, maskMove350), (EN.Certificate.SharedKeys.v27996,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 177), mark55, mark177, template284, [
       (EN.Certificate.SharedKeys.v24966, maskMove350), (EN.Certificate.SharedKeys.v28005,
       maskMove1090)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9888
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9920


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 178), mark55, mark178, template284, [
      (EN.Certificate.SharedKeys.v24968, maskMove350), (EN.Certificate.SharedKeys.v28006,
      maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 179), mark55, mark179, template284, [
       (EN.Certificate.SharedKeys.v24967, maskMove350), (EN.Certificate.SharedKeys.v28004,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 180), mark55, mark180, template284, [
       (EN.Certificate.SharedKeys.v24970, maskMove350), (EN.Certificate.SharedKeys.v28008,
       maskMove1090)]⟩,
     ⟨(blockIndex 55), (blockIndex 181), mark55, mark181, template285, [
       (EN.Certificate.SharedKeys.v25020, maskMove352), (EN.Certificate.SharedKeys.v28036,
       maskMove1092)]⟩,
     ⟨(blockIndex 55), (blockIndex 182), mark55, mark182, template285, [
       (EN.Certificate.SharedKeys.v25028, maskMove352), (EN.Certificate.SharedKeys.v28045,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 183), mark55, mark183, template285, [
       (EN.Certificate.SharedKeys.v25042, maskMove352), (EN.Certificate.SharedKeys.v28053,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 184), mark55, mark184, template285, [
       (EN.Certificate.SharedKeys.v25036, maskMove352), (EN.Certificate.SharedKeys.v28054,
       maskMove1092)]⟩,
     ⟨(blockIndex 55), (blockIndex 185), mark55, mark185, template285, [
       (EN.Certificate.SharedKeys.v25028, maskMove353), (EN.Certificate.SharedKeys.v28035,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 186), mark55, mark186, template285, [
       (EN.Certificate.SharedKeys.v25043, maskMove352), (EN.Certificate.SharedKeys.v28058,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 187), mark55, mark187, template285, [
       (EN.Certificate.SharedKeys.v25044, maskMove352), (EN.Certificate.SharedKeys.v28059,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 188), mark55, mark188, template285, [
       (EN.Certificate.SharedKeys.v25043, maskMove353), (EN.Certificate.SharedKeys.v28055,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 189), mark55, mark189, template285, [
       (EN.Certificate.SharedKeys.v25045, maskMove353), (EN.Certificate.SharedKeys.v28057,
       maskMove1093)]⟩,
     ⟨(blockIndex 55), (blockIndex 190), mark55, mark190, template286, [
       (EN.Certificate.SharedKeys.v24943, maskMove382), (EN.Certificate.SharedKeys.v28778,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 191), mark55, mark191, template286, [
       (EN.Certificate.SharedKeys.v24934, maskMove382), (EN.Certificate.SharedKeys.v28788,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 192), mark55, mark192, template286, [
       (EN.Certificate.SharedKeys.v24958, maskMove382), (EN.Certificate.SharedKeys.v28805,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 193), mark55, mark193, template286, [
       (EN.Certificate.SharedKeys.v24951, maskMove382), (EN.Certificate.SharedKeys.v28806,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 194), mark55, mark194, template286, [
       (EN.Certificate.SharedKeys.v24960, maskMove382), (EN.Certificate.SharedKeys.v28810,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 195), mark55, mark195, template286, [
       (EN.Certificate.SharedKeys.v24963, maskMove382), (EN.Certificate.SharedKeys.v28811,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 196), mark55, mark196, template286, [
       (EN.Certificate.SharedKeys.v24961, maskMove382), (EN.Certificate.SharedKeys.v28807,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 197), mark55, mark197, template286, [
       (EN.Certificate.SharedKeys.v24964, maskMove382), (EN.Certificate.SharedKeys.v28809,
       maskMove1131)]⟩,
     ⟨(blockIndex 55), (blockIndex 198), mark55, mark198, template287, [
       (EN.Certificate.SharedKeys.v25027, maskMove385), (EN.Certificate.SharedKeys.v28856,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 199), mark55, mark199, template287, [
       (EN.Certificate.SharedKeys.v25019, maskMove386), (EN.Certificate.SharedKeys.v28866,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 200), mark55, mark200, template287, [
       (EN.Certificate.SharedKeys.v25034, maskMove386), (EN.Certificate.SharedKeys.v28883,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 201), mark55, mark201, template287, [
       (EN.Certificate.SharedKeys.v25035, maskMove385), (EN.Certificate.SharedKeys.v28884,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 202), mark55, mark202, template287, [
       (EN.Certificate.SharedKeys.v25026, maskMove386), (EN.Certificate.SharedKeys.v28845,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 203), mark55, mark203, template287, [
       (EN.Certificate.SharedKeys.v25038, maskMove386), (EN.Certificate.SharedKeys.v28888,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 204), mark55, mark204, template287, [
       (EN.Certificate.SharedKeys.v25041, maskMove386), (EN.Certificate.SharedKeys.v28889,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 205), mark55, mark205, template287, [
       (EN.Certificate.SharedKeys.v25037, maskMove386), (EN.Certificate.SharedKeys.v28885,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 206), mark55, mark206, template287, [
       (EN.Certificate.SharedKeys.v25040, maskMove386), (EN.Certificate.SharedKeys.v28887,
       maskMove1133)]⟩,
     ⟨(blockIndex 55), (blockIndex 207), mark55, mark207, template288, [
       (EN.Certificate.SharedKeys.v27340, maskMove393), (EN.Certificate.SharedKeys.v29494,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 208), mark55, mark208, template288, [
       (EN.Certificate.SharedKeys.v27339, maskMove394), (EN.Certificate.SharedKeys.v29505,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 209), mark55, mark209, template288, [
       (EN.Certificate.SharedKeys.v27353, maskMove394), (EN.Certificate.SharedKeys.v29524,
       maskMove1145)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9920
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9952


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 210), mark55, mark210, template288, [
      (EN.Certificate.SharedKeys.v27348, maskMove394), (EN.Certificate.SharedKeys.v29525,
      maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 211), mark55, mark211, template288, [
       (EN.Certificate.SharedKeys.v27355, maskMove394), (EN.Certificate.SharedKeys.v29530,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 212), mark55, mark212, template288, [
       (EN.Certificate.SharedKeys.v27359, maskMove394), (EN.Certificate.SharedKeys.v29531,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 213), mark55, mark213, template288, [
       (EN.Certificate.SharedKeys.v27358, maskMove394), (EN.Certificate.SharedKeys.v29526,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 214), mark55, mark214, template288, [
       (EN.Certificate.SharedKeys.v27356, maskMove394), (EN.Certificate.SharedKeys.v29527,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 215), mark55, mark215, template288, [
       (EN.Certificate.SharedKeys.v27360, maskMove394), (EN.Certificate.SharedKeys.v29529,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 216), mark55, mark216, template289, [
       (EN.Certificate.SharedKeys.v27377, maskMove397), (EN.Certificate.SharedKeys.v29585,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 217), mark55, mark217, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove401), (EN.Certificate.SharedKeys.v29596,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 218), mark55, mark218, template289, [
       (EN.Certificate.SharedKeys.v27382, maskMove402), (EN.Certificate.SharedKeys.v29615,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 219), mark55, mark219, template289, [
       (EN.Certificate.SharedKeys.v27383, maskMove399), (EN.Certificate.SharedKeys.v29616,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 220), mark55, mark220, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove402), (EN.Certificate.SharedKeys.v29573,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 221), mark55, mark221, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove401), (EN.Certificate.SharedKeys.v29621,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 222), mark55, mark222, template289, [
       (EN.Certificate.SharedKeys.v27387, maskMove402), (EN.Certificate.SharedKeys.v29622,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 223), mark55, mark223, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove402), (EN.Certificate.SharedKeys.v29617,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 224), mark55, mark224, template289, [
       (EN.Certificate.SharedKeys.v27384, maskMove402), (EN.Certificate.SharedKeys.v29618,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 225), mark55, mark225, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove402), (EN.Certificate.SharedKeys.v29620,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 226), mark55, mark226, template290, [
       (EN.Certificate.SharedKeys.v27646, maskMove503), (EN.Certificate.SharedKeys.v29823,
       maskMove1247)]⟩,
     ⟨(blockIndex 55), (blockIndex 227), mark55, mark227, template290, [
       (EN.Certificate.SharedKeys.v27636, maskMove503), (EN.Certificate.SharedKeys.v29822,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 228), mark55, mark228, template290, [
       (EN.Certificate.SharedKeys.v27645, maskMove503), (EN.Certificate.SharedKeys.v29831,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 229), mark55, mark229, template290, [
       (EN.Certificate.SharedKeys.v27647, maskMove503), (EN.Certificate.SharedKeys.v29833,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 230), mark55, mark230, template290, [
       (EN.Certificate.SharedKeys.v27649, maskMove503), (EN.Certificate.SharedKeys.v29837,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 231), mark55, mark231, template290, [
       (EN.Certificate.SharedKeys.v27653, maskMove503), (EN.Certificate.SharedKeys.v29839,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 232), mark55, mark232, template290, [
       (EN.Certificate.SharedKeys.v27651, maskMove503), (EN.Certificate.SharedKeys.v29834,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 233), mark55, mark233, template290, [
       (EN.Certificate.SharedKeys.v27652, maskMove503), (EN.Certificate.SharedKeys.v29836,
       maskMove1248)]⟩,
     ⟨(blockIndex 55), (blockIndex 234), mark55, mark234, template291, [
       (EN.Certificate.SharedKeys.v27702, maskMove506), (EN.Certificate.SharedKeys.v29869,
       maskMove1250)]⟩,
     ⟨(blockIndex 55), (blockIndex 235), mark55, mark235, template291, [
       (EN.Certificate.SharedKeys.v27692, maskMove506), (EN.Certificate.SharedKeys.v29868,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 236), mark55, mark236, template291, [
       (EN.Certificate.SharedKeys.v27701, maskMove506), (EN.Certificate.SharedKeys.v29877,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 237), mark55, mark237, template291, [
       (EN.Certificate.SharedKeys.v27703, maskMove506), (EN.Certificate.SharedKeys.v29879,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 238), mark55, mark238, template291, [
       (EN.Certificate.SharedKeys.v27693, maskMove505), (EN.Certificate.SharedKeys.v29860,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 239), mark55, mark239, template291, [
       (EN.Certificate.SharedKeys.v27705, maskMove506), (EN.Certificate.SharedKeys.v29883,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 240), mark55, mark240, template291, [
       (EN.Certificate.SharedKeys.v27709, maskMove506), (EN.Certificate.SharedKeys.v29885,
       maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 241), mark55, mark241, template291, [
       (EN.Certificate.SharedKeys.v27707, maskMove506), (EN.Certificate.SharedKeys.v29880,
       maskMove1251)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9952
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives9984


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 242), mark55, mark242, template291, [
      (EN.Certificate.SharedKeys.v27708, maskMove506), (EN.Certificate.SharedKeys.v29882,
      maskMove1251)]⟩,
     ⟨(blockIndex 55), (blockIndex 243), mark55, mark243, template292, [
       (EN.Certificate.SharedKeys.v28787, maskMove514), (EN.Certificate.SharedKeys.v30070,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 244), mark55, mark244, template292, [
       (EN.Certificate.SharedKeys.v28777, maskMove514), (EN.Certificate.SharedKeys.v30081,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 245), mark55, mark245, template292, [
       (EN.Certificate.SharedKeys.v28796, maskMove514), (EN.Certificate.SharedKeys.v30100,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 246), mark55, mark246, template292, [
       (EN.Certificate.SharedKeys.v28798, maskMove514), (EN.Certificate.SharedKeys.v30101,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 247), mark55, mark247, template292, [
       (EN.Certificate.SharedKeys.v28802, maskMove514), (EN.Certificate.SharedKeys.v30106,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 248), mark55, mark248, template292, [
       (EN.Certificate.SharedKeys.v28804, maskMove514), (EN.Certificate.SharedKeys.v30107,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 249), mark55, mark249, template292, [
       (EN.Certificate.SharedKeys.v28799, maskMove514), (EN.Certificate.SharedKeys.v30102,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 250), mark55, mark250, template292, [
       (EN.Certificate.SharedKeys.v28800, maskMove514), (EN.Certificate.SharedKeys.v30104,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 251), mark55, mark251, template292, [
       (EN.Certificate.SharedKeys.v28801, maskMove514), (EN.Certificate.SharedKeys.v30105,
       maskMove1257)]⟩,
     ⟨(blockIndex 55), (blockIndex 252), mark55, mark252, template293, [
       (EN.Certificate.SharedKeys.v28865, maskMove516), (EN.Certificate.SharedKeys.v30161,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 253), mark55, mark253, template293, [
       (EN.Certificate.SharedKeys.v28855, maskMove516), (EN.Certificate.SharedKeys.v30172,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 254), mark55, mark254, template293, [
       (EN.Certificate.SharedKeys.v28874, maskMove516), (EN.Certificate.SharedKeys.v30191,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 255), mark55, mark255, template293, [
       (EN.Certificate.SharedKeys.v28876, maskMove516), (EN.Certificate.SharedKeys.v30192,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 256), mark55, mark256, template293, [
       (EN.Certificate.SharedKeys.v28844, maskMove516), (EN.Certificate.SharedKeys.v30149,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 257), mark55, mark257, template293, [
       (EN.Certificate.SharedKeys.v28880, maskMove516), (EN.Certificate.SharedKeys.v30197,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 258), mark55, mark258, template293, [
       (EN.Certificate.SharedKeys.v28882, maskMove516), (EN.Certificate.SharedKeys.v30198,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 259), mark55, mark259, template293, [
       (EN.Certificate.SharedKeys.v28877, maskMove516), (EN.Certificate.SharedKeys.v30193,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 260), mark55, mark260, template293, [
       (EN.Certificate.SharedKeys.v28878, maskMove516), (EN.Certificate.SharedKeys.v30195,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 261), mark55, mark261, template293, [
       (EN.Certificate.SharedKeys.v28879, maskMove516), (EN.Certificate.SharedKeys.v30196,
       maskMove1259)]⟩,
     ⟨(blockIndex 55), (blockIndex 262), mark55, mark262, template294, [
       (EN.Certificate.SharedKeys.v27977, maskMove552), (EN.Certificate.SharedKeys.v30080,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 263), mark55, mark263, template294, [
       (EN.Certificate.SharedKeys.v27966, maskMove552), (EN.Certificate.SharedKeys.v30069,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 264), mark55, mark264, template294, [
       (EN.Certificate.SharedKeys.v27976, maskMove552), (EN.Certificate.SharedKeys.v30090,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 265), mark55, mark265, template294, [
       (EN.Certificate.SharedKeys.v27978, maskMove552), (EN.Certificate.SharedKeys.v30092,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 266), mark55, mark266, template294, [
       (EN.Certificate.SharedKeys.v27981, maskMove552), (EN.Certificate.SharedKeys.v30097,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 267), mark55, mark267, template294, [
       (EN.Certificate.SharedKeys.v27985, maskMove552), (EN.Certificate.SharedKeys.v30099,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 268), mark55, mark268, template294, [
       (EN.Certificate.SharedKeys.v27980, maskMove552), (EN.Certificate.SharedKeys.v30093,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 269), mark55, mark269, template294, [
       (EN.Certificate.SharedKeys.v27983, maskMove552), (EN.Certificate.SharedKeys.v30094,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 270), mark55, mark270, template294, [
       (EN.Certificate.SharedKeys.v27984, maskMove552), (EN.Certificate.SharedKeys.v30096,
       maskMove1321)]⟩,
     ⟨(blockIndex 55), (blockIndex 271), mark55, mark271, template295, [
       (EN.Certificate.SharedKeys.v28044, maskMove555), (EN.Certificate.SharedKeys.v30171,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 272), mark55, mark272, template295, [
       (EN.Certificate.SharedKeys.v28033, maskMove555), (EN.Certificate.SharedKeys.v30160,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 273), mark55, mark273, template295, [
       (EN.Certificate.SharedKeys.v28043, maskMove555), (EN.Certificate.SharedKeys.v30181,
       maskMove1323)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives9984
end
end
end
