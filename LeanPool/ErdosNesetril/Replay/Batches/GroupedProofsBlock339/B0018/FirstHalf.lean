/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block339.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock339.B0018 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17472


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 220), mark146, mark220, template410, [
      (EN.Certificate.SharedKeys.v44281, maskMove464), (EN.Certificate.SharedKeys.v44592,
      maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 221), mark146, mark221, template410, [
       (EN.Certificate.SharedKeys.v44283, maskMove464), (EN.Certificate.SharedKeys.v44594,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 222), mark146, mark222, template410, [
       (EN.Certificate.SharedKeys.v44270, maskMove464), (EN.Certificate.SharedKeys.v44584,
       maskMove1213)]⟩,
     ⟨(blockIndex 146), (blockIndex 225), mark146, mark225, template410, [
       (EN.Certificate.SharedKeys.v44277, maskMove464), (EN.Certificate.SharedKeys.v44590,
       maskMove1213)]⟩,
     ⟨(blockIndex 146), (blockIndex 226), mark146, mark226, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove558), (EN.Certificate.SharedKeys.v44360,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 228), mark146, mark228, template411, [
       (EN.Certificate.SharedKeys.v44045, maskMove558), (EN.Certificate.SharedKeys.v44368,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 229), mark146, mark229, template411, [
       (EN.Certificate.SharedKeys.v44048, maskMove562), (EN.Certificate.SharedKeys.v44399,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 230), mark146, mark230, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove562), (EN.Certificate.SharedKeys.v44398,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 232), mark146, mark232, template411, [
       (EN.Certificate.SharedKeys.v44045, maskMove562), (EN.Certificate.SharedKeys.v44381,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 233), mark146, mark233, template411, [
       (EN.Certificate.SharedKeys.v44047, maskMove562), (EN.Certificate.SharedKeys.v44386,
       maskMove1325)]⟩,
     ⟨(blockIndex 146), (blockIndex 234), mark146, mark234, template412, [
       (EN.Certificate.SharedKeys.v44064, maskMove568), (EN.Certificate.SharedKeys.v44432,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 236), mark146, mark236, template412, [
       (EN.Certificate.SharedKeys.v44070, maskMove568), (EN.Certificate.SharedKeys.v44440,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 237), mark146, mark237, template412, [
       (EN.Certificate.SharedKeys.v44056, maskMove568), (EN.Certificate.SharedKeys.v44410,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 238), mark146, mark238, template412, [
       (EN.Certificate.SharedKeys.v44082, maskMove568), (EN.Certificate.SharedKeys.v44471,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 239), mark146, mark239, template412, [
       (EN.Certificate.SharedKeys.v44080, maskMove568), (EN.Certificate.SharedKeys.v44470,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 241), mark146, mark241, template412, [
       (EN.Certificate.SharedKeys.v44074, maskMove568), (EN.Certificate.SharedKeys.v44453,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 242), mark146, mark242, template412, [
       (EN.Certificate.SharedKeys.v44077, maskMove568), (EN.Certificate.SharedKeys.v44458,
       maskMove1333)]⟩,
     ⟨(blockIndex 146), (blockIndex 243), mark146, mark243, template413, [
       (EN.Certificate.SharedKeys.v44346, maskMove574), (EN.Certificate.SharedKeys.v44608,
       maskMove1337)]⟩,
     ⟨(blockIndex 146), (blockIndex 244), mark146, mark244, template413, [
       (EN.Certificate.SharedKeys.v44356, maskMove574), (EN.Certificate.SharedKeys.v44618,
       maskMove1337)]⟩,
     ⟨(blockIndex 146), (blockIndex 245), mark146, mark245, template413, [
       (EN.Certificate.SharedKeys.v44366, maskMove574), (EN.Certificate.SharedKeys.v44624,
       maskMove1337)]⟩,
     ⟨(blockIndex 146), (blockIndex 246), mark146, mark246, template413, [
       (EN.Certificate.SharedKeys.v44391, maskMove574), (EN.Certificate.SharedKeys.v44629,
       maskMove1339)]⟩,
     ⟨(blockIndex 146), (blockIndex 247), mark146, mark247, template413, [
       (EN.Certificate.SharedKeys.v44388, maskMove574), (EN.Certificate.SharedKeys.v44630,
       maskMove1337)]⟩,
     ⟨(blockIndex 146), (blockIndex 248), mark146, mark248, template413, [
       (EN.Certificate.SharedKeys.v44373, maskMove574), (EN.Certificate.SharedKeys.v44607,
       maskMove1339)]⟩,
     ⟨(blockIndex 146), (blockIndex 249), mark146, mark249, template413, [
       (EN.Certificate.SharedKeys.v44393, maskMove574), (EN.Certificate.SharedKeys.v44633,
       maskMove1339)]⟩,
     ⟨(blockIndex 146), (blockIndex 250), mark146, mark250, template413, [
       (EN.Certificate.SharedKeys.v44379, maskMove574), (EN.Certificate.SharedKeys.v44617,
       maskMove1339)]⟩,
     ⟨(blockIndex 146), (blockIndex 251), mark146, mark251, template413, [
       (EN.Certificate.SharedKeys.v44384, maskMove574), (EN.Certificate.SharedKeys.v44623,
       maskMove1339)]⟩,
     ⟨(blockIndex 146), (blockIndex 252), mark146, mark252, template414, [
       (EN.Certificate.SharedKeys.v44418, maskMove578), (EN.Certificate.SharedKeys.v44652,
       maskMove1343)]⟩,
     ⟨(blockIndex 146), (blockIndex 253), mark146, mark253, template414, [
       (EN.Certificate.SharedKeys.v44428, maskMove578), (EN.Certificate.SharedKeys.v44662,
       maskMove1343)]⟩,
     ⟨(blockIndex 146), (blockIndex 254), mark146, mark254, template414, [
       (EN.Certificate.SharedKeys.v44438, maskMove578), (EN.Certificate.SharedKeys.v44668,
       maskMove1343)]⟩,
     ⟨(blockIndex 146), (blockIndex 255), mark146, mark255, template414, [
       (EN.Certificate.SharedKeys.v44408, maskMove578), (EN.Certificate.SharedKeys.v44640,
       maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 256), mark146, mark256, template414, [
       (EN.Certificate.SharedKeys.v44463, maskMove578), (EN.Certificate.SharedKeys.v44673,
       maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 257), mark146, mark257, template414, [
       (EN.Certificate.SharedKeys.v44460, maskMove578), (EN.Certificate.SharedKeys.v44674,
       maskMove1343)]⟩] (by checked_rfl)

end Representatives17472

namespace Representatives17504


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 258), mark146, mark258, template414, [
      (EN.Certificate.SharedKeys.v44445, maskMove578), (EN.Certificate.SharedKeys.v44651,
      maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 259), mark146, mark259, template414, [
       (EN.Certificate.SharedKeys.v44465, maskMove578), (EN.Certificate.SharedKeys.v44677,
       maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 260), mark146, mark260, template414, [
       (EN.Certificate.SharedKeys.v44451, maskMove578), (EN.Certificate.SharedKeys.v44661,
       maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 261), mark146, mark261, template414, [
       (EN.Certificate.SharedKeys.v44456, maskMove578), (EN.Certificate.SharedKeys.v44667,
       maskMove1345)]⟩,
     ⟨(blockIndex 146), (blockIndex 281), mark146, mark281, template417, [
       (EN.Certificate.SharedKeys.v44606, maskMove614), (EN.Certificate.SharedKeys.v44704,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 283), mark146, mark283, template417, [
       (EN.Certificate.SharedKeys.v44622, maskMove614), (EN.Certificate.SharedKeys.v44709,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 284), mark146, mark284, template417, [
       (EN.Certificate.SharedKeys.v44626, maskMove614), (EN.Certificate.SharedKeys.v44711,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 285), mark146, mark285, template417, [
       (EN.Certificate.SharedKeys.v44627, maskMove614), (EN.Certificate.SharedKeys.v44713,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 286), mark146, mark286, template417, [
       (EN.Certificate.SharedKeys.v44606, maskMove616), (EN.Certificate.SharedKeys.v44686,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 289), mark146, mark289, template417, [
       (EN.Certificate.SharedKeys.v44616, maskMove616), (EN.Certificate.SharedKeys.v44694,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 290), mark146, mark290, template417, [
       (EN.Certificate.SharedKeys.v44622, maskMove616), (EN.Certificate.SharedKeys.v44699,
       maskMove1394)]⟩,
     ⟨(blockIndex 146), (blockIndex 291), mark146, mark291, template418, [
       (EN.Certificate.SharedKeys.v44650, maskMove620), (EN.Certificate.SharedKeys.v44750,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 293), mark146, mark293, template418, [
       (EN.Certificate.SharedKeys.v44666, maskMove620), (EN.Certificate.SharedKeys.v44755,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 294), mark146, mark294, template418, [
       (EN.Certificate.SharedKeys.v44639, maskMove620), (EN.Certificate.SharedKeys.v44723,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 295), mark146, mark295, template418, [
       (EN.Certificate.SharedKeys.v44670, maskMove620), (EN.Certificate.SharedKeys.v44757,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 296), mark146, mark296, template418, [
       (EN.Certificate.SharedKeys.v44671, maskMove620), (EN.Certificate.SharedKeys.v44759,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 297), mark146, mark297, template418, [
       (EN.Certificate.SharedKeys.v44650, maskMove622), (EN.Certificate.SharedKeys.v44732,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 300), mark146, mark300, template418, [
       (EN.Certificate.SharedKeys.v44660, maskMove622), (EN.Certificate.SharedKeys.v44740,
       maskMove1402)]⟩,
     ⟨(blockIndex 146), (blockIndex 301), mark146, mark301, template418, [
       (EN.Certificate.SharedKeys.v44666, maskMove622), (EN.Certificate.SharedKeys.v44745,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 147), mark147, mark147, template401, [
       (EN.Certificate.SharedKeys.v38093, maskMove274), (EN.Certificate.SharedKeys.v43718,
       maskMove1023)]⟩,
     ⟨(blockIndex 147), (blockIndex 148), mark147, mark148, template401, [
       (EN.Certificate.SharedKeys.v38094, maskMove275), (EN.Certificate.SharedKeys.v43715,
       maskMove1026)]⟩,
     ⟨(blockIndex 147), (blockIndex 149), mark147, mark149, template401, [
       (EN.Certificate.SharedKeys.v38095, maskMove274), (EN.Certificate.SharedKeys.v43719,
       maskMove1023)]⟩,
     ⟨(blockIndex 147), (blockIndex 150), mark147, mark150, template401, [
       (EN.Certificate.SharedKeys.v38096, maskMove275), (EN.Certificate.SharedKeys.v43717,
       maskMove1032)]⟩,
     ⟨(blockIndex 147), (blockIndex 151), mark147, mark151, template401, [
       (EN.Certificate.SharedKeys.v38097, maskMove275), (EN.Certificate.SharedKeys.v43719,
       maskMove1026)]⟩,
     ⟨(blockIndex 147), (blockIndex 152), mark147, mark152, template402, [
       (EN.Certificate.SharedKeys.v12163, maskMove32)]⟩,
     ⟨(blockIndex 147), (blockIndex 153), mark147, mark153, template403, [
       (EN.Certificate.SharedKeys.v37868, maskMove391), (EN.Certificate.SharedKeys.v38656,
       maskMove1140)]⟩,
     ⟨(blockIndex 147), (blockIndex 154), mark147, mark154, template402, [
       (EN.Certificate.SharedKeys.v12175, maskMove34)]⟩,
     ⟨(blockIndex 147), (blockIndex 155), mark147, mark155, template403, [
       (EN.Certificate.SharedKeys.v37870, maskMove393), (EN.Certificate.SharedKeys.v38658,
       maskMove1141)]⟩,
     ⟨(blockIndex 147), (blockIndex 156), mark147, mark156, template402, [
       (EN.Certificate.SharedKeys.v12193, maskMove32)]⟩,
     ⟨(blockIndex 147), (blockIndex 157), mark147, mark157, template403, [
       (EN.Certificate.SharedKeys.v37856, maskMove391), (EN.Certificate.SharedKeys.v38647,
       maskMove1140)]⟩,
     ⟨(blockIndex 147), (blockIndex 158), mark147, mark158, template402, [
       (EN.Certificate.SharedKeys.v12211, maskMove32)]⟩,
     ⟨(blockIndex 147), (blockIndex 159), mark147, mark159, template403, [
       (EN.Certificate.SharedKeys.v37864, maskMove391), (EN.Certificate.SharedKeys.v38654,
       maskMove1140)]⟩] (by checked_rfl)

end Representatives17504

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17536


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 160), mark147, mark160, template402, [
      (EN.Certificate.SharedKeys.v12224, maskMove32)]⟩,
     ⟨(blockIndex 147), (blockIndex 161), mark147, mark161, template403, [
       (EN.Certificate.SharedKeys.v37871, maskMove391), (EN.Certificate.SharedKeys.v38659,
       maskMove1140)]⟩,
     ⟨(blockIndex 147), (blockIndex 162), mark147, mark162, template402, [
       (EN.Certificate.SharedKeys.v12230, maskMove32)]⟩,
     ⟨(blockIndex 147), (blockIndex 163), mark147, mark163, template403, [
       (EN.Certificate.SharedKeys.v37872, maskMove391), (EN.Certificate.SharedKeys.v38660,
       maskMove1140)]⟩,
     ⟨(blockIndex 147), (blockIndex 164), mark147, mark164, template403, [
       (EN.Certificate.SharedKeys.v37860, maskMove391), (EN.Certificate.SharedKeys.v38651,
       maskMove1140)]⟩,
     ⟨(blockIndex 147), (blockIndex 165), mark147, mark165, template404, [
       (EN.Certificate.SharedKeys.v43786, maskMove401), (EN.Certificate.SharedKeys.v44000,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 166), mark147, mark166, template404, [
       (EN.Certificate.SharedKeys.v43788, maskMove405), (EN.Certificate.SharedKeys.v44001,
       maskMove1145)]⟩,
     ⟨(blockIndex 147), (blockIndex 167), mark147, mark167, template404, [
       (EN.Certificate.SharedKeys.v43781, maskMove401), (EN.Certificate.SharedKeys.v44008,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 168), mark147, mark168, template404, [
       (EN.Certificate.SharedKeys.v43781, maskMove402), (EN.Certificate.SharedKeys.v43981,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 169), mark147, mark169, template404, [
       (EN.Certificate.SharedKeys.v43794, maskMove401), (EN.Certificate.SharedKeys.v44030,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 170), mark147, mark170, template404, [
       (EN.Certificate.SharedKeys.v43796, maskMove401), (EN.Certificate.SharedKeys.v44031,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 171), mark147, mark171, template404, [
       (EN.Certificate.SharedKeys.v43797, maskMove401), (EN.Certificate.SharedKeys.v44032,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 172), mark147, mark172, template404, [
       (EN.Certificate.SharedKeys.v43791, maskMove401), (EN.Certificate.SharedKeys.v44019,
       maskMove1144)]⟩,
     ⟨(blockIndex 147), (blockIndex 173), mark147, mark173, template405, [
       (EN.Certificate.SharedKeys.v38623, maskMove410), (EN.Certificate.SharedKeys.v41514,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 174), mark147, mark174, template405, [
       (EN.Certificate.SharedKeys.v38635, maskMove410), (EN.Certificate.SharedKeys.v41532,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 175), mark147, mark175, template405, [
       (EN.Certificate.SharedKeys.v38632, maskMove410), (EN.Certificate.SharedKeys.v41534,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 176), mark147, mark176, template405, [
       (EN.Certificate.SharedKeys.v38613, maskMove410), (EN.Certificate.SharedKeys.v41503,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 177), mark147, mark177, template405, [
       (EN.Certificate.SharedKeys.v38630, maskMove410), (EN.Certificate.SharedKeys.v41530,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 178), mark147, mark178, template405, [
       (EN.Certificate.SharedKeys.v38631, maskMove410), (EN.Certificate.SharedKeys.v41523,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 179), mark147, mark179, template405, [
       (EN.Certificate.SharedKeys.v38636, maskMove410), (EN.Certificate.SharedKeys.v41533,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 180), mark147, mark180, template405, [
       (EN.Certificate.SharedKeys.v38633, maskMove410), (EN.Certificate.SharedKeys.v41535,
       maskMove1148)]⟩,
     ⟨(blockIndex 147), (blockIndex 181), mark147, mark181, template406, [
       (EN.Certificate.SharedKeys.v43988, maskMove414), (EN.Certificate.SharedKeys.v44248,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 182), mark147, mark182, template406, [
       (EN.Certificate.SharedKeys.v43998, maskMove414), (EN.Certificate.SharedKeys.v44258,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 183), mark147, mark183, template406, [
       (EN.Certificate.SharedKeys.v44006, maskMove414), (EN.Certificate.SharedKeys.v44265,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 184), mark147, mark184, template406, [
       (EN.Certificate.SharedKeys.v43979, maskMove414), (EN.Certificate.SharedKeys.v44237,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 185), mark147, mark185, template406, [
       (EN.Certificate.SharedKeys.v44022, maskMove414), (EN.Certificate.SharedKeys.v44286,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 186), mark147, mark186, template406, [
       (EN.Certificate.SharedKeys.v44026, maskMove414), (EN.Certificate.SharedKeys.v44290,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 187), mark147, mark187, template406, [
       (EN.Certificate.SharedKeys.v44012, maskMove414), (EN.Certificate.SharedKeys.v44272,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 188), mark147, mark188, template406, [
       (EN.Certificate.SharedKeys.v44028, maskMove414), (EN.Certificate.SharedKeys.v44292,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 189), mark147, mark189, template406, [
       (EN.Certificate.SharedKeys.v44017, maskMove414), (EN.Certificate.SharedKeys.v44279,
       maskMove1152)]⟩,
     ⟨(blockIndex 147), (blockIndex 190), mark147, mark190, template407, [
       (EN.Certificate.SharedKeys.v38656, maskMove445), (EN.Certificate.SharedKeys.v41537,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 191), mark147, mark191, template407, [
       (EN.Certificate.SharedKeys.v38629, maskMove445), (EN.Certificate.SharedKeys.v41519,
       maskMove1191)]⟩] (by checked_rfl)

end Representatives17536

namespace Representatives17568


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 192), mark147, mark192, template407, [
      (EN.Certificate.SharedKeys.v38647, maskMove445), (EN.Certificate.SharedKeys.v41541,
      maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 193), mark147, mark193, template407, [
       (EN.Certificate.SharedKeys.v38619, maskMove445), (EN.Certificate.SharedKeys.v41509,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 194), mark147, mark194, template407, [
       (EN.Certificate.SharedKeys.v38659, maskMove445), (EN.Certificate.SharedKeys.v41540,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 195), mark147, mark195, template407, [
       (EN.Certificate.SharedKeys.v38636, maskMove445), (EN.Certificate.SharedKeys.v41533,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 196), mark147, mark196, template407, [
       (EN.Certificate.SharedKeys.v38642, maskMove445), (EN.Certificate.SharedKeys.v41527,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 197), mark147, mark197, template407, [
       (EN.Certificate.SharedKeys.v38651, maskMove445), (EN.Certificate.SharedKeys.v41542,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 198), mark147, mark198, template408, [
       (EN.Certificate.SharedKeys.v44000, maskMove448), (EN.Certificate.SharedKeys.v44259,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 199), mark147, mark199, template408, [
       (EN.Certificate.SharedKeys.v43990, maskMove448), (EN.Certificate.SharedKeys.v44251,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 200), mark147, mark200, template408, [
       (EN.Certificate.SharedKeys.v44008, maskMove448), (EN.Certificate.SharedKeys.v44266,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 201), mark147, mark201, template408, [
       (EN.Certificate.SharedKeys.v43981, maskMove448), (EN.Certificate.SharedKeys.v44238,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 202), mark147, mark202, template408, [
       (EN.Certificate.SharedKeys.v44024, maskMove448), (EN.Certificate.SharedKeys.v44289,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 203), mark147, mark203, template408, [
       (EN.Certificate.SharedKeys.v44031, maskMove448), (EN.Certificate.SharedKeys.v44293,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 204), mark147, mark204, template408, [
       (EN.Certificate.SharedKeys.v44028, maskMove448), (EN.Certificate.SharedKeys.v44292,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 205), mark147, mark205, template408, [
       (EN.Certificate.SharedKeys.v44014, maskMove448), (EN.Certificate.SharedKeys.v44275,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 206), mark147, mark206, template408, [
       (EN.Certificate.SharedKeys.v44019, maskMove448), (EN.Certificate.SharedKeys.v44280,
       maskMove1195)]⟩,
     ⟨(blockIndex 147), (blockIndex 207), mark147, mark207, template409, [
       (EN.Certificate.SharedKeys.v41514, maskMove454), (EN.Certificate.SharedKeys.v42904,
       maskMove1199)]⟩,
     ⟨(blockIndex 147), (blockIndex 208), mark147, mark208, template409, [
       (EN.Certificate.SharedKeys.v41517, maskMove455), (EN.Certificate.SharedKeys.v42907,
       maskMove1201)]⟩,
     ⟨(blockIndex 147), (blockIndex 209), mark147, mark209, template409, [
       (EN.Certificate.SharedKeys.v41534, maskMove454), (EN.Certificate.SharedKeys.v42912,
       maskMove1199)]⟩,
     ⟨(blockIndex 147), (blockIndex 210), mark147, mark210, template409, [
       (EN.Certificate.SharedKeys.v41495, maskMove454), (EN.Certificate.SharedKeys.v42898,
       maskMove1199)]⟩,
     ⟨(blockIndex 147), (blockIndex 211), mark147, mark211, template409, [
       (EN.Certificate.SharedKeys.v41530, maskMove454), (EN.Certificate.SharedKeys.v42910,
       maskMove1199)]⟩,
     ⟨(blockIndex 147), (blockIndex 212), mark147, mark212, template409, [
       (EN.Certificate.SharedKeys.v41523, maskMove454), (EN.Certificate.SharedKeys.v42904,
       maskMove1203)]⟩,
     ⟨(blockIndex 147), (blockIndex 213), mark147, mark213, template409, [
       (EN.Certificate.SharedKeys.v41531, maskMove454), (EN.Certificate.SharedKeys.v42911,
       maskMove1199)]⟩,
     ⟨(blockIndex 147), (blockIndex 214), mark147, mark214, template409, [
       (EN.Certificate.SharedKeys.v41525, maskMove455), (EN.Certificate.SharedKeys.v42907,
       maskMove1205)]⟩,
     ⟨(blockIndex 147), (blockIndex 215), mark147, mark215, template409, [
       (EN.Certificate.SharedKeys.v41535, maskMove454), (EN.Certificate.SharedKeys.v42912,
       maskMove1203)]⟩,
     ⟨(blockIndex 147), (blockIndex 216), mark147, mark216, template410, [
       (EN.Certificate.SharedKeys.v44248, maskMove464), (EN.Certificate.SharedKeys.v44585,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 217), mark147, mark217, template410, [
       (EN.Certificate.SharedKeys.v44250, maskMove465), (EN.Certificate.SharedKeys.v44587,
       maskMove1211)]⟩,
     ⟨(blockIndex 147), (blockIndex 218), mark147, mark218, template410, [
       (EN.Certificate.SharedKeys.v44265, maskMove464), (EN.Certificate.SharedKeys.v44591,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 219), mark147, mark219, template410, [
       (EN.Certificate.SharedKeys.v44237, maskMove464), (EN.Certificate.SharedKeys.v44577,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 220), mark147, mark220, template410, [
       (EN.Certificate.SharedKeys.v44283, maskMove464), (EN.Certificate.SharedKeys.v44594,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 221), mark147, mark221, template410, [
       (EN.Certificate.SharedKeys.v44290, maskMove464), (EN.Certificate.SharedKeys.v44596,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 222), mark147, mark222, template410, [
       (EN.Certificate.SharedKeys.v44272, maskMove464), (EN.Certificate.SharedKeys.v44585,
       maskMove1213)]⟩,
     ⟨(blockIndex 147), (blockIndex 223), mark147, mark223, template410, [
       (EN.Certificate.SharedKeys.v44291, maskMove464), (EN.Certificate.SharedKeys.v44597,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives17568

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17600


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 224), mark147, mark224, template410, [
      (EN.Certificate.SharedKeys.v44274, maskMove465), (EN.Certificate.SharedKeys.v44587,
      maskMove1215)]⟩,
     ⟨(blockIndex 147), (blockIndex 225), mark147, mark225, template410, [
       (EN.Certificate.SharedKeys.v44279, maskMove464), (EN.Certificate.SharedKeys.v44591,
       maskMove1213)]⟩,
     ⟨(blockIndex 147), (blockIndex 226), mark147, mark226, template411, [
       (EN.Certificate.SharedKeys.v44038, maskMove562), (EN.Certificate.SharedKeys.v44358,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 227), mark147, mark227, template411, [
       (EN.Certificate.SharedKeys.v44039, maskMove562), (EN.Certificate.SharedKeys.v44359,
       maskMove1326)]⟩,
     ⟨(blockIndex 147), (blockIndex 228), mark147, mark228, template411, [
       (EN.Certificate.SharedKeys.v44036, maskMove562), (EN.Certificate.SharedKeys.v44367,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 229), mark147, mark229, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove562), (EN.Certificate.SharedKeys.v44398,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 230), mark147, mark230, template411, [
       (EN.Certificate.SharedKeys.v44033, maskMove562), (EN.Certificate.SharedKeys.v44396,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 231), mark147, mark231, template411, [
       (EN.Certificate.SharedKeys.v44034, maskMove562), (EN.Certificate.SharedKeys.v44397,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 232), mark147, mark232, template411, [
       (EN.Certificate.SharedKeys.v44035, maskMove562), (EN.Certificate.SharedKeys.v44380,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 233), mark147, mark233, template411, [
       (EN.Certificate.SharedKeys.v44037, maskMove562), (EN.Certificate.SharedKeys.v44385,
       maskMove1325)]⟩,
     ⟨(blockIndex 147), (blockIndex 234), mark147, mark234, template412, [
       (EN.Certificate.SharedKeys.v44062, maskMove568), (EN.Certificate.SharedKeys.v44430,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 235), mark147, mark235, template412, [
       (EN.Certificate.SharedKeys.v44063, maskMove570), (EN.Certificate.SharedKeys.v44431,
       maskMove1334)]⟩,
     ⟨(blockIndex 147), (blockIndex 236), mark147, mark236, template412, [
       (EN.Certificate.SharedKeys.v44069, maskMove568), (EN.Certificate.SharedKeys.v44439,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 237), mark147, mark237, template412, [
       (EN.Certificate.SharedKeys.v44055, maskMove568), (EN.Certificate.SharedKeys.v44409,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 238), mark147, mark238, template412, [
       (EN.Certificate.SharedKeys.v44080, maskMove568), (EN.Certificate.SharedKeys.v44470,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 239), mark147, mark239, template412, [
       (EN.Certificate.SharedKeys.v44078, maskMove568), (EN.Certificate.SharedKeys.v44468,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 240), mark147, mark240, template412, [
       (EN.Certificate.SharedKeys.v44079, maskMove568), (EN.Certificate.SharedKeys.v44469,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 241), mark147, mark241, template412, [
       (EN.Certificate.SharedKeys.v44073, maskMove568), (EN.Certificate.SharedKeys.v44452,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 242), mark147, mark242, template412, [
       (EN.Certificate.SharedKeys.v44076, maskMove568), (EN.Certificate.SharedKeys.v44457,
       maskMove1333)]⟩,
     ⟨(blockIndex 147), (blockIndex 243), mark147, mark243, template413, [
       (EN.Certificate.SharedKeys.v44345, maskMove574), (EN.Certificate.SharedKeys.v44607,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 244), mark147, mark244, template413, [
       (EN.Certificate.SharedKeys.v44355, maskMove574), (EN.Certificate.SharedKeys.v44617,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 245), mark147, mark245, template413, [
       (EN.Certificate.SharedKeys.v44365, maskMove574), (EN.Certificate.SharedKeys.v44623,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 246), mark147, mark246, template413, [
       (EN.Certificate.SharedKeys.v44388, maskMove574), (EN.Certificate.SharedKeys.v44630,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 247), mark147, mark247, template413, [
       (EN.Certificate.SharedKeys.v44387, maskMove574), (EN.Certificate.SharedKeys.v44629,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 248), mark147, mark248, template413, [
       (EN.Certificate.SharedKeys.v44372, maskMove574), (EN.Certificate.SharedKeys.v44608,
       maskMove1339)]⟩,
     ⟨(blockIndex 147), (blockIndex 249), mark147, mark249, template413, [
       (EN.Certificate.SharedKeys.v44389, maskMove574), (EN.Certificate.SharedKeys.v44633,
       maskMove1337)]⟩,
     ⟨(blockIndex 147), (blockIndex 250), mark147, mark250, template413, [
       (EN.Certificate.SharedKeys.v44378, maskMove574), (EN.Certificate.SharedKeys.v44618,
       maskMove1339)]⟩,
     ⟨(blockIndex 147), (blockIndex 251), mark147, mark251, template413, [
       (EN.Certificate.SharedKeys.v44383, maskMove574), (EN.Certificate.SharedKeys.v44624,
       maskMove1339)]⟩,
     ⟨(blockIndex 147), (blockIndex 252), mark147, mark252, template414, [
       (EN.Certificate.SharedKeys.v44417, maskMove578), (EN.Certificate.SharedKeys.v44651,
       maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 253), mark147, mark253, template414, [
       (EN.Certificate.SharedKeys.v44427, maskMove578), (EN.Certificate.SharedKeys.v44661,
       maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 254), mark147, mark254, template414, [
       (EN.Certificate.SharedKeys.v44437, maskMove578), (EN.Certificate.SharedKeys.v44667,
       maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 255), mark147, mark255, template414, [
       (EN.Certificate.SharedKeys.v44407, maskMove578), (EN.Certificate.SharedKeys.v44640,
       maskMove1343)]⟩] (by checked_rfl)

end Representatives17600

namespace Representatives17632


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 256), mark147, mark256, template414, [
      (EN.Certificate.SharedKeys.v44460, maskMove578), (EN.Certificate.SharedKeys.v44674,
      maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 257), mark147, mark257, template414, [
       (EN.Certificate.SharedKeys.v44459, maskMove578), (EN.Certificate.SharedKeys.v44673,
       maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 258), mark147, mark258, template414, [
       (EN.Certificate.SharedKeys.v44444, maskMove578), (EN.Certificate.SharedKeys.v44652,
       maskMove1345)]⟩,
     ⟨(blockIndex 147), (blockIndex 259), mark147, mark259, template414, [
       (EN.Certificate.SharedKeys.v44461, maskMove578), (EN.Certificate.SharedKeys.v44677,
       maskMove1343)]⟩,
     ⟨(blockIndex 147), (blockIndex 260), mark147, mark260, template414, [
       (EN.Certificate.SharedKeys.v44450, maskMove578), (EN.Certificate.SharedKeys.v44662,
       maskMove1345)]⟩,
     ⟨(blockIndex 147), (blockIndex 261), mark147, mark261, template414, [
       (EN.Certificate.SharedKeys.v44455, maskMove578), (EN.Certificate.SharedKeys.v44668,
       maskMove1345)]⟩,
     ⟨(blockIndex 147), (blockIndex 262), mark147, mark262, template415, [
       (EN.Certificate.SharedKeys.v44358, maskMove608), (EN.Certificate.SharedKeys.v44619,
       maskMove1380)]⟩,
     ⟨(blockIndex 147), (blockIndex 263), mark147, mark263, template415, [
       (EN.Certificate.SharedKeys.v44347, maskMove608), (EN.Certificate.SharedKeys.v44611,
       maskMove1380)]⟩,
     ⟨(blockIndex 147), (blockIndex 264), mark147, mark264, template415, [
       (EN.Certificate.SharedKeys.v44367, maskMove608), (EN.Certificate.SharedKeys.v44625,
       maskMove1380)]⟩,
     ⟨(blockIndex 147), (blockIndex 265), mark147, mark265, template415, [
       (EN.Certificate.SharedKeys.v44393, maskMove608), (EN.Certificate.SharedKeys.v44633,
       maskMove1382)]⟩,
     ⟨(blockIndex 147), (blockIndex 266), mark147, mark266, template415, [
       (EN.Certificate.SharedKeys.v44396, maskMove608), (EN.Certificate.SharedKeys.v44634,
       maskMove1380)]⟩,
     ⟨(blockIndex 147), (blockIndex 267), mark147, mark267, template415, [
       (EN.Certificate.SharedKeys.v44389, maskMove608), (EN.Certificate.SharedKeys.v44633,
       maskMove1380)]⟩,
     ⟨(blockIndex 147), (blockIndex 268), mark147, mark268, template415, [
       (EN.Certificate.SharedKeys.v44374, maskMove608), (EN.Certificate.SharedKeys.v44611,
       maskMove1382)]⟩,
     ⟨(blockIndex 147), (blockIndex 269), mark147, mark269, template415, [
       (EN.Certificate.SharedKeys.v44380, maskMove608), (EN.Certificate.SharedKeys.v44619,
       maskMove1382)]⟩,
     ⟨(blockIndex 147), (blockIndex 270), mark147, mark270, template415, [
       (EN.Certificate.SharedKeys.v44385, maskMove608), (EN.Certificate.SharedKeys.v44625,
       maskMove1382)]⟩,
     ⟨(blockIndex 147), (blockIndex 271), mark147, mark271, template416, [
       (EN.Certificate.SharedKeys.v44430, maskMove611), (EN.Certificate.SharedKeys.v44663,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 272), mark147, mark272, template416, [
       (EN.Certificate.SharedKeys.v44419, maskMove611), (EN.Certificate.SharedKeys.v44655,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 273), mark147, mark273, template416, [
       (EN.Certificate.SharedKeys.v44439, maskMove611), (EN.Certificate.SharedKeys.v44669,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 274), mark147, mark274, template416, [
       (EN.Certificate.SharedKeys.v44409, maskMove611), (EN.Certificate.SharedKeys.v44641,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 275), mark147, mark275, template416, [
       (EN.Certificate.SharedKeys.v44465, maskMove611), (EN.Certificate.SharedKeys.v44677,
       maskMove1388)]⟩,
     ⟨(blockIndex 147), (blockIndex 276), mark147, mark276, template416, [
       (EN.Certificate.SharedKeys.v44468, maskMove611), (EN.Certificate.SharedKeys.v44678,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 277), mark147, mark277, template416, [
       (EN.Certificate.SharedKeys.v44461, maskMove611), (EN.Certificate.SharedKeys.v44677,
       maskMove1386)]⟩,
     ⟨(blockIndex 147), (blockIndex 278), mark147, mark278, template416, [
       (EN.Certificate.SharedKeys.v44446, maskMove611), (EN.Certificate.SharedKeys.v44655,
       maskMove1388)]⟩,
     ⟨(blockIndex 147), (blockIndex 279), mark147, mark279, template416, [
       (EN.Certificate.SharedKeys.v44452, maskMove611), (EN.Certificate.SharedKeys.v44663,
       maskMove1388)]⟩,
     ⟨(blockIndex 147), (blockIndex 280), mark147, mark280, template416, [
       (EN.Certificate.SharedKeys.v44457, maskMove611), (EN.Certificate.SharedKeys.v44669,
       maskMove1388)]⟩,
     ⟨(blockIndex 147), (blockIndex 281), mark147, mark281, template417, [
       (EN.Certificate.SharedKeys.v44607, maskMove614), (EN.Certificate.SharedKeys.v44705,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 282), mark147, mark282, template417, [
       (EN.Certificate.SharedKeys.v44609, maskMove615), (EN.Certificate.SharedKeys.v44707,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 283), mark147, mark283, template417, [
       (EN.Certificate.SharedKeys.v44623, maskMove614), (EN.Certificate.SharedKeys.v44710,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 284), mark147, mark284, template417, [
       (EN.Certificate.SharedKeys.v44627, maskMove614), (EN.Certificate.SharedKeys.v44713,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 285), mark147, mark285, template417, [
       (EN.Certificate.SharedKeys.v44629, maskMove614), (EN.Certificate.SharedKeys.v44715,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 286), mark147, mark286, template417, [
       (EN.Certificate.SharedKeys.v44608, maskMove616), (EN.Certificate.SharedKeys.v44687,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 287), mark147, mark287, template417, [
       (EN.Certificate.SharedKeys.v44631, maskMove614), (EN.Certificate.SharedKeys.v44716,
       maskMove1394)]⟩] (by checked_rfl)

end Representatives17632

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17664


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 288), mark147, mark288, template417, [
      (EN.Certificate.SharedKeys.v44610, maskMove617), (EN.Certificate.SharedKeys.v44689,
      maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 289), mark147, mark289, template417, [
       (EN.Certificate.SharedKeys.v44618, maskMove616), (EN.Certificate.SharedKeys.v44695,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 290), mark147, mark290, template417, [
       (EN.Certificate.SharedKeys.v44624, maskMove616), (EN.Certificate.SharedKeys.v44700,
       maskMove1394)]⟩,
     ⟨(blockIndex 147), (blockIndex 291), mark147, mark291, template418, [
       (EN.Certificate.SharedKeys.v44651, maskMove620), (EN.Certificate.SharedKeys.v44751,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 292), mark147, mark292, template418, [
       (EN.Certificate.SharedKeys.v44653, maskMove621), (EN.Certificate.SharedKeys.v44753,
       maskMove1404)]⟩,
     ⟨(blockIndex 147), (blockIndex 293), mark147, mark293, template418, [
       (EN.Certificate.SharedKeys.v44667, maskMove620), (EN.Certificate.SharedKeys.v44756,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 294), mark147, mark294, template418, [
       (EN.Certificate.SharedKeys.v44640, maskMove620), (EN.Certificate.SharedKeys.v44724,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 295), mark147, mark295, template418, [
       (EN.Certificate.SharedKeys.v44671, maskMove620), (EN.Certificate.SharedKeys.v44759,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 296), mark147, mark296, template418, [
       (EN.Certificate.SharedKeys.v44673, maskMove620), (EN.Certificate.SharedKeys.v44761,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 297), mark147, mark297, template418, [
       (EN.Certificate.SharedKeys.v44652, maskMove622), (EN.Certificate.SharedKeys.v44733,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 298), mark147, mark298, template418, [
       (EN.Certificate.SharedKeys.v44675, maskMove620), (EN.Certificate.SharedKeys.v44762,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 299), mark147, mark299, template418, [
       (EN.Certificate.SharedKeys.v44654, maskMove623), (EN.Certificate.SharedKeys.v44735,
       maskMove1404)]⟩,
     ⟨(blockIndex 147), (blockIndex 300), mark147, mark300, template418, [
       (EN.Certificate.SharedKeys.v44662, maskMove622), (EN.Certificate.SharedKeys.v44741,
       maskMove1402)]⟩,
     ⟨(blockIndex 147), (blockIndex 301), mark147, mark301, template418, [
       (EN.Certificate.SharedKeys.v44668, maskMove622), (EN.Certificate.SharedKeys.v44746,
       maskMove1402)]⟩,
     ⟨(blockIndex 148), (blockIndex 148), mark148, mark148, template401, [
       (EN.Certificate.SharedKeys.v38099, maskMove274), (EN.Certificate.SharedKeys.v43714,
       maskMove1028)]⟩,
     ⟨(blockIndex 148), (blockIndex 150), mark148, mark150, template401, [
       (EN.Certificate.SharedKeys.v38101, maskMove274), (EN.Certificate.SharedKeys.v43716,
       maskMove1025)]⟩,
     ⟨(blockIndex 148), (blockIndex 151), mark148, mark151, template401, [
       (EN.Certificate.SharedKeys.v38103, maskMove274), (EN.Certificate.SharedKeys.v43717,
       maskMove1027)]⟩,
     ⟨(blockIndex 148), (blockIndex 152), mark148, mark152, template402, [
       (EN.Certificate.SharedKeys.v12156, maskMove33)]⟩,
     ⟨(blockIndex 148), (blockIndex 153), mark148, mark153, template403, [
       (EN.Certificate.SharedKeys.v37863, maskMove392), (EN.Certificate.SharedKeys.v38618,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 154), mark148, mark154, template402, [
       (EN.Certificate.SharedKeys.v12169, maskMove34)]⟩,
     ⟨(blockIndex 148), (blockIndex 155), mark148, mark155, template403, [
       (EN.Certificate.SharedKeys.v37865, maskMove392), (EN.Certificate.SharedKeys.v38620,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 156), mark148, mark156, template402, [
       (EN.Certificate.SharedKeys.v12187, maskMove33)]⟩,
     ⟨(blockIndex 148), (blockIndex 157), mark148, mark157, template403, [
       (EN.Certificate.SharedKeys.v37854, maskMove392), (EN.Certificate.SharedKeys.v38615,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 158), mark148, mark158, template402, [
       (EN.Certificate.SharedKeys.v12205, maskMove32)]⟩,
     ⟨(blockIndex 148), (blockIndex 159), mark148, mark159, template403, [
       (EN.Certificate.SharedKeys.v37862, maskMove391), (EN.Certificate.SharedKeys.v38617,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 160), mark148, mark160, template402, [
       (EN.Certificate.SharedKeys.v12211, maskMove33)]⟩,
     ⟨(blockIndex 148), (blockIndex 161), mark148, mark161, template403, [
       (EN.Certificate.SharedKeys.v37864, maskMove392), (EN.Certificate.SharedKeys.v38619,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 162), mark148, mark162, template402, [
       (EN.Certificate.SharedKeys.v12218, maskMove33)]⟩,
     ⟨(blockIndex 148), (blockIndex 163), mark148, mark163, template403, [
       (EN.Certificate.SharedKeys.v37866, maskMove392), (EN.Certificate.SharedKeys.v38621,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 164), mark148, mark164, template403, [
       (EN.Certificate.SharedKeys.v37858, maskMove392), (EN.Certificate.SharedKeys.v38616,
       maskMove1140)]⟩,
     ⟨(blockIndex 148), (blockIndex 165), mark148, mark165, template404, [
       (EN.Certificate.SharedKeys.v43785, maskMove403), (EN.Certificate.SharedKeys.v43996,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 166), mark148, mark166, template404, [
       (EN.Certificate.SharedKeys.v43787, maskMove405), (EN.Certificate.SharedKeys.v43997,
       maskMove1145)]⟩] (by checked_rfl)

end Representatives17664

namespace Representatives17696


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 167), mark148, mark167, template404, [
      (EN.Certificate.SharedKeys.v43780, maskMove403), (EN.Certificate.SharedKeys.v44005,
      maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 168), mark148, mark168, template404, [
       (EN.Certificate.SharedKeys.v43780, maskMove404), (EN.Certificate.SharedKeys.v43978,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 169), mark148, mark169, template404, [
       (EN.Certificate.SharedKeys.v43793, maskMove401), (EN.Certificate.SharedKeys.v44023,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 170), mark148, mark170, template404, [
       (EN.Certificate.SharedKeys.v43794, maskMove403), (EN.Certificate.SharedKeys.v44024,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 171), mark148, mark171, template404, [
       (EN.Certificate.SharedKeys.v43795, maskMove403), (EN.Certificate.SharedKeys.v44025,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 172), mark148, mark172, template404, [
       (EN.Certificate.SharedKeys.v43790, maskMove403), (EN.Certificate.SharedKeys.v44016,
       maskMove1144)]⟩,
     ⟨(blockIndex 148), (blockIndex 173), mark148, mark173, template405, [
       (EN.Certificate.SharedKeys.v38612, maskMove411), (EN.Certificate.SharedKeys.v41493,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 174), mark148, mark174, template405, [
       (EN.Certificate.SharedKeys.v38620, maskMove411), (EN.Certificate.SharedKeys.v41496,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 175), mark148, mark175, template405, [
       (EN.Certificate.SharedKeys.v38615, maskMove411), (EN.Certificate.SharedKeys.v41498,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 176), mark148, mark176, template405, [
       (EN.Certificate.SharedKeys.v38611, maskMove410), (EN.Certificate.SharedKeys.v41492,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 177), mark148, mark177, template405, [
       (EN.Certificate.SharedKeys.v38613, maskMove411), (EN.Certificate.SharedKeys.v41495,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 178), mark148, mark178, template405, [
       (EN.Certificate.SharedKeys.v38614, maskMove411), (EN.Certificate.SharedKeys.v41494,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 179), mark148, mark179, template405, [
       (EN.Certificate.SharedKeys.v38621, maskMove411), (EN.Certificate.SharedKeys.v41497,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 180), mark148, mark180, template405, [
       (EN.Certificate.SharedKeys.v38616, maskMove411), (EN.Certificate.SharedKeys.v41499,
       maskMove1148)]⟩,
     ⟨(blockIndex 148), (blockIndex 181), mark148, mark181, template406, [
       (EN.Certificate.SharedKeys.v43987, maskMove415), (EN.Certificate.SharedKeys.v44246,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 182), mark148, mark182, template406, [
       (EN.Certificate.SharedKeys.v43997, maskMove414), (EN.Certificate.SharedKeys.v44256,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 183), mark148, mark183, template406, [
       (EN.Certificate.SharedKeys.v44005, maskMove415), (EN.Certificate.SharedKeys.v44263,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 184), mark148, mark184, template406, [
       (EN.Certificate.SharedKeys.v43978, maskMove415), (EN.Certificate.SharedKeys.v44235,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 185), mark148, mark185, template406, [
       (EN.Certificate.SharedKeys.v44021, maskMove414), (EN.Certificate.SharedKeys.v44282,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 186), mark148, mark186, template406, [
       (EN.Certificate.SharedKeys.v44022, maskMove415), (EN.Certificate.SharedKeys.v44283,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 187), mark148, mark187, template406, [
       (EN.Certificate.SharedKeys.v44011, maskMove415), (EN.Certificate.SharedKeys.v44270,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 188), mark148, mark188, template406, [
       (EN.Certificate.SharedKeys.v44025, maskMove415), (EN.Certificate.SharedKeys.v44284,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 189), mark148, mark189, template406, [
       (EN.Certificate.SharedKeys.v44016, maskMove415), (EN.Certificate.SharedKeys.v44277,
       maskMove1152)]⟩,
     ⟨(blockIndex 148), (blockIndex 190), mark148, mark190, template407, [
       (EN.Certificate.SharedKeys.v38653, maskMove445), (EN.Certificate.SharedKeys.v41508,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 191), mark148, mark191, template407, [
       (EN.Certificate.SharedKeys.v38627, maskMove445), (EN.Certificate.SharedKeys.v41505,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 192), mark148, mark192, template407, [
       (EN.Certificate.SharedKeys.v38645, maskMove445), (EN.Certificate.SharedKeys.v41510,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 193), mark148, mark193, template407, [
       (EN.Certificate.SharedKeys.v38617, maskMove445), (EN.Certificate.SharedKeys.v41504,
       maskMove1191)]⟩,
     ⟨(blockIndex 148), (blockIndex 194), mark148, mark194, template407, [
       (EN.Certificate.SharedKeys.v38654, maskMove445), (EN.Certificate.SharedKeys.v41509,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 195), mark148, mark195, template407, [
       (EN.Certificate.SharedKeys.v38634, maskMove445), (EN.Certificate.SharedKeys.v41507,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 196), mark148, mark196, template407, [
       (EN.Certificate.SharedKeys.v38640, maskMove445), (EN.Certificate.SharedKeys.v41506,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 197), mark148, mark197, template407, [
       (EN.Certificate.SharedKeys.v38649, maskMove445), (EN.Certificate.SharedKeys.v41511,
       maskMove1192)]⟩,
     ⟨(blockIndex 148), (blockIndex 198), mark148, mark198, template408, [
       (EN.Certificate.SharedKeys.v43999, maskMove448), (EN.Certificate.SharedKeys.v44257,
       maskMove1196)]⟩] (by checked_rfl)

end Representatives17696

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17728


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 199), mark148, mark199, template408, [
      (EN.Certificate.SharedKeys.v43989, maskMove448), (EN.Certificate.SharedKeys.v44249,
      maskMove1195)]⟩,
     ⟨(blockIndex 148), (blockIndex 200), mark148, mark200, template408, [
       (EN.Certificate.SharedKeys.v44007, maskMove448), (EN.Certificate.SharedKeys.v44264,
       maskMove1196)]⟩,
     ⟨(blockIndex 148), (blockIndex 201), mark148, mark201, template408, [
       (EN.Certificate.SharedKeys.v43980, maskMove448), (EN.Certificate.SharedKeys.v44236,
       maskMove1196)]⟩,
     ⟨(blockIndex 148), (blockIndex 202), mark148, mark202, template408, [
       (EN.Certificate.SharedKeys.v44023, maskMove448), (EN.Certificate.SharedKeys.v44287,
       maskMove1195)]⟩,
     ⟨(blockIndex 148), (blockIndex 203), mark148, mark203, template408, [
       (EN.Certificate.SharedKeys.v44030, maskMove448), (EN.Certificate.SharedKeys.v44289,
       maskMove1196)]⟩,
     ⟨(blockIndex 148), (blockIndex 204), mark148, mark204, template408, [
       (EN.Certificate.SharedKeys.v44027, maskMove448), (EN.Certificate.SharedKeys.v44288,
       maskMove1196)]⟩,
     ⟨(blockIndex 148), (blockIndex 205), mark148, mark205, template408, [
       (EN.Certificate.SharedKeys.v44013, maskMove448), (EN.Certificate.SharedKeys.v44273,
       maskMove1195)]⟩,
     ⟨(blockIndex 148), (blockIndex 206), mark148, mark206, template408, [
       (EN.Certificate.SharedKeys.v44018, maskMove448), (EN.Certificate.SharedKeys.v44278,
       maskMove1196)]⟩,
     ⟨(blockIndex 148), (blockIndex 207), mark148, mark207, template409, [
       (EN.Certificate.SharedKeys.v41501, maskMove454), (EN.Certificate.SharedKeys.v42897,
       maskMove1200)]⟩,
     ⟨(blockIndex 148), (blockIndex 208), mark148, mark208, template409, [
       (EN.Certificate.SharedKeys.v41505, maskMove454), (EN.Certificate.SharedKeys.v42899,
       maskMove1200)]⟩,
     ⟨(blockIndex 148), (blockIndex 209), mark148, mark209, template409, [
       (EN.Certificate.SharedKeys.v41510, maskMove454), (EN.Certificate.SharedKeys.v42901,
       maskMove1200)]⟩,
     ⟨(blockIndex 148), (blockIndex 210), mark148, mark210, template409, [
       (EN.Certificate.SharedKeys.v41492, maskMove454), (EN.Certificate.SharedKeys.v42896,
       maskMove1199)]⟩,
     ⟨(blockIndex 148), (blockIndex 211), mark148, mark211, template409, [
       (EN.Certificate.SharedKeys.v41503, maskMove454), (EN.Certificate.SharedKeys.v42898,
       maskMove1200)]⟩,
     ⟨(blockIndex 148), (blockIndex 212), mark148, mark212, template409, [
       (EN.Certificate.SharedKeys.v41502, maskMove454), (EN.Certificate.SharedKeys.v42897,
       maskMove1204)]⟩,
     ⟨(blockIndex 148), (blockIndex 213), mark148, mark213, template409, [
       (EN.Certificate.SharedKeys.v41507, maskMove454), (EN.Certificate.SharedKeys.v42900,
       maskMove1200)]⟩,
     ⟨(blockIndex 148), (blockIndex 214), mark148, mark214, template409, [
       (EN.Certificate.SharedKeys.v41506, maskMove454), (EN.Certificate.SharedKeys.v42899,
       maskMove1204)]⟩,
     ⟨(blockIndex 148), (blockIndex 215), mark148, mark215, template409, [
       (EN.Certificate.SharedKeys.v41511, maskMove454), (EN.Certificate.SharedKeys.v42901,
       maskMove1204)]⟩,
     ⟨(blockIndex 148), (blockIndex 216), mark148, mark216, template410, [
       (EN.Certificate.SharedKeys.v44247, maskMove464), (EN.Certificate.SharedKeys.v44584,
       maskMove1210)]⟩,
     ⟨(blockIndex 148), (blockIndex 217), mark148, mark217, template410, [
       (EN.Certificate.SharedKeys.v44249, maskMove465), (EN.Certificate.SharedKeys.v44586,
       maskMove1211)]⟩,
     ⟨(blockIndex 148), (blockIndex 218), mark148, mark218, template410, [
       (EN.Certificate.SharedKeys.v44264, maskMove464), (EN.Certificate.SharedKeys.v44590,
       maskMove1210)]⟩,
     ⟨(blockIndex 148), (blockIndex 219), mark148, mark219, template410, [
       (EN.Certificate.SharedKeys.v44236, maskMove464), (EN.Certificate.SharedKeys.v44576,
       maskMove1210)]⟩,
     ⟨(blockIndex 148), (blockIndex 220), mark148, mark220, template410, [
       (EN.Certificate.SharedKeys.v44282, maskMove464), (EN.Certificate.SharedKeys.v44593,
       maskMove1209)]⟩,
     ⟨(blockIndex 148), (blockIndex 221), mark148, mark221, template410, [
       (EN.Certificate.SharedKeys.v44286, maskMove464), (EN.Certificate.SharedKeys.v44594,
       maskMove1210)]⟩,
     ⟨(blockIndex 148), (blockIndex 222), mark148, mark222, template410, [
       (EN.Certificate.SharedKeys.v44271, maskMove464), (EN.Certificate.SharedKeys.v44584,
       maskMove1214)]⟩,
     ⟨(blockIndex 148), (blockIndex 223), mark148, mark223, template410, [
       (EN.Certificate.SharedKeys.v44288, maskMove464), (EN.Certificate.SharedKeys.v44595,
       maskMove1210)]⟩,
     ⟨(blockIndex 148), (blockIndex 224), mark148, mark224, template410, [
       (EN.Certificate.SharedKeys.v44273, maskMove465), (EN.Certificate.SharedKeys.v44586,
       maskMove1215)]⟩,
     ⟨(blockIndex 148), (blockIndex 225), mark148, mark225, template410, [
       (EN.Certificate.SharedKeys.v44278, maskMove464), (EN.Certificate.SharedKeys.v44590,
       maskMove1214)]⟩,
     ⟨(blockIndex 148), (blockIndex 226), mark148, mark226, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove559), (EN.Certificate.SharedKeys.v44356,
       maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 227), mark148, mark227, template411, [
       (EN.Certificate.SharedKeys.v44041, maskMove560), (EN.Certificate.SharedKeys.v44357,
       maskMove1326)]⟩,
     ⟨(blockIndex 148), (blockIndex 228), mark148, mark228, template411, [
       (EN.Certificate.SharedKeys.v44045, maskMove559), (EN.Certificate.SharedKeys.v44366,
       maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 229), mark148, mark229, template411, [
       (EN.Certificate.SharedKeys.v44049, maskMove562), (EN.Certificate.SharedKeys.v44395,
       maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 230), mark148, mark230, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove563), (EN.Certificate.SharedKeys.v44393,
       maskMove1325)]⟩] (by checked_rfl)

end Representatives17728

namespace Representatives17760


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 231), mark148, mark231, template411, [
      (EN.Certificate.SharedKeys.v44041, maskMove564), (EN.Certificate.SharedKeys.v44394,
      maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 232), mark148, mark232, template411, [
       (EN.Certificate.SharedKeys.v44045, maskMove563), (EN.Certificate.SharedKeys.v44379,
       maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 233), mark148, mark233, template411, [
       (EN.Certificate.SharedKeys.v44047, maskMove563), (EN.Certificate.SharedKeys.v44384,
       maskMove1325)]⟩,
     ⟨(blockIndex 148), (blockIndex 234), mark148, mark234, template412, [
       (EN.Certificate.SharedKeys.v44064, maskMove569), (EN.Certificate.SharedKeys.v44428,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 235), mark148, mark235, template412, [
       (EN.Certificate.SharedKeys.v44065, maskMove570), (EN.Certificate.SharedKeys.v44429,
       maskMove1334)]⟩,
     ⟨(blockIndex 148), (blockIndex 236), mark148, mark236, template412, [
       (EN.Certificate.SharedKeys.v44070, maskMove569), (EN.Certificate.SharedKeys.v44438,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 237), mark148, mark237, template412, [
       (EN.Certificate.SharedKeys.v44056, maskMove569), (EN.Certificate.SharedKeys.v44408,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 238), mark148, mark238, template412, [
       (EN.Certificate.SharedKeys.v44083, maskMove568), (EN.Certificate.SharedKeys.v44467,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 239), mark148, mark239, template412, [
       (EN.Certificate.SharedKeys.v44080, maskMove569), (EN.Certificate.SharedKeys.v44465,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 240), mark148, mark240, template412, [
       (EN.Certificate.SharedKeys.v44081, maskMove570), (EN.Certificate.SharedKeys.v44466,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 241), mark148, mark241, template412, [
       (EN.Certificate.SharedKeys.v44074, maskMove569), (EN.Certificate.SharedKeys.v44451,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 242), mark148, mark242, template412, [
       (EN.Certificate.SharedKeys.v44077, maskMove569), (EN.Certificate.SharedKeys.v44456,
       maskMove1333)]⟩,
     ⟨(blockIndex 148), (blockIndex 243), mark148, mark243, template413, [
       (EN.Certificate.SharedKeys.v44346, maskMove575), (EN.Certificate.SharedKeys.v44606,
       maskMove1337)]⟩,
     ⟨(blockIndex 148), (blockIndex 244), mark148, mark244, template413, [
       (EN.Certificate.SharedKeys.v44357, maskMove574), (EN.Certificate.SharedKeys.v44616,
       maskMove1337)]⟩,
     ⟨(blockIndex 148), (blockIndex 245), mark148, mark245, template413, [
       (EN.Certificate.SharedKeys.v44366, maskMove575), (EN.Certificate.SharedKeys.v44622,
       maskMove1337)]⟩,
     ⟨(blockIndex 148), (blockIndex 246), mark148, mark246, template413, [
       (EN.Certificate.SharedKeys.v44392, maskMove574), (EN.Certificate.SharedKeys.v44627,
       maskMove1339)]⟩,
     ⟨(blockIndex 148), (blockIndex 247), mark148, mark247, template413, [
       (EN.Certificate.SharedKeys.v44388, maskMove575), (EN.Certificate.SharedKeys.v44627,
       maskMove1337)]⟩,
     ⟨(blockIndex 148), (blockIndex 248), mark148, mark248, template413, [
       (EN.Certificate.SharedKeys.v44373, maskMove575), (EN.Certificate.SharedKeys.v44606,
       maskMove1339)]⟩,
     ⟨(blockIndex 148), (blockIndex 249), mark148, mark249, template413, [
       (EN.Certificate.SharedKeys.v44394, maskMove575), (EN.Certificate.SharedKeys.v44628,
       maskMove1337)]⟩,
     ⟨(blockIndex 148), (blockIndex 250), mark148, mark250, template413, [
       (EN.Certificate.SharedKeys.v44379, maskMove575), (EN.Certificate.SharedKeys.v44616,
       maskMove1339)]⟩,
     ⟨(blockIndex 148), (blockIndex 251), mark148, mark251, template413, [
       (EN.Certificate.SharedKeys.v44384, maskMove575), (EN.Certificate.SharedKeys.v44622,
       maskMove1339)]⟩,
     ⟨(blockIndex 148), (blockIndex 252), mark148, mark252, template414, [
       (EN.Certificate.SharedKeys.v44418, maskMove579), (EN.Certificate.SharedKeys.v44650,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 253), mark148, mark253, template414, [
       (EN.Certificate.SharedKeys.v44429, maskMove578), (EN.Certificate.SharedKeys.v44660,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 254), mark148, mark254, template414, [
       (EN.Certificate.SharedKeys.v44438, maskMove579), (EN.Certificate.SharedKeys.v44666,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 255), mark148, mark255, template414, [
       (EN.Certificate.SharedKeys.v44408, maskMove579), (EN.Certificate.SharedKeys.v44639,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 256), mark148, mark256, template414, [
       (EN.Certificate.SharedKeys.v44464, maskMove578), (EN.Certificate.SharedKeys.v44671,
       maskMove1345)]⟩,
     ⟨(blockIndex 148), (blockIndex 257), mark148, mark257, template414, [
       (EN.Certificate.SharedKeys.v44460, maskMove579), (EN.Certificate.SharedKeys.v44671,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 258), mark148, mark258, template414, [
       (EN.Certificate.SharedKeys.v44445, maskMove579), (EN.Certificate.SharedKeys.v44650,
       maskMove1345)]⟩,
     ⟨(blockIndex 148), (blockIndex 259), mark148, mark259, template414, [
       (EN.Certificate.SharedKeys.v44466, maskMove579), (EN.Certificate.SharedKeys.v44672,
       maskMove1343)]⟩,
     ⟨(blockIndex 148), (blockIndex 260), mark148, mark260, template414, [
       (EN.Certificate.SharedKeys.v44451, maskMove579), (EN.Certificate.SharedKeys.v44660,
       maskMove1345)]⟩,
     ⟨(blockIndex 148), (blockIndex 261), mark148, mark261, template414, [
       (EN.Certificate.SharedKeys.v44456, maskMove579), (EN.Certificate.SharedKeys.v44666,
       maskMove1345)]⟩,
     ⟨(blockIndex 148), (blockIndex 262), mark148, mark262, template415, [
       (EN.Certificate.SharedKeys.v44360, maskMove608), (EN.Certificate.SharedKeys.v44618,
       maskMove1381)]⟩] (by checked_rfl)

end Representatives17760

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17792


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 263), mark148, mark263, template415, [
      (EN.Certificate.SharedKeys.v44348, maskMove608), (EN.Certificate.SharedKeys.v44610,
      maskMove1380)]⟩,
     ⟨(blockIndex 148), (blockIndex 264), mark148, mark264, template415, [
       (EN.Certificate.SharedKeys.v44368, maskMove608), (EN.Certificate.SharedKeys.v44624,
       maskMove1381)]⟩,
     ⟨(blockIndex 148), (blockIndex 265), mark148, mark265, template415, [
       (EN.Certificate.SharedKeys.v44395, maskMove608), (EN.Certificate.SharedKeys.v44631,
       maskMove1382)]⟩,
     ⟨(blockIndex 148), (blockIndex 266), mark148, mark266, template415, [
       (EN.Certificate.SharedKeys.v44398, maskMove608), (EN.Certificate.SharedKeys.v44633,
       maskMove1383)]⟩,
     ⟨(blockIndex 148), (blockIndex 267), mark148, mark267, template415, [
       (EN.Certificate.SharedKeys.v44390, maskMove608), (EN.Certificate.SharedKeys.v44632,
       maskMove1380)]⟩,
     ⟨(blockIndex 148), (blockIndex 268), mark148, mark268, template415, [
       (EN.Certificate.SharedKeys.v44375, maskMove608), (EN.Certificate.SharedKeys.v44609,
       maskMove1382)]⟩,
     ⟨(blockIndex 148), (blockIndex 269), mark148, mark269, template415, [
       (EN.Certificate.SharedKeys.v44381, maskMove608), (EN.Certificate.SharedKeys.v44617,
       maskMove1383)]⟩,
     ⟨(blockIndex 148), (blockIndex 270), mark148, mark270, template415, [
       (EN.Certificate.SharedKeys.v44386, maskMove608), (EN.Certificate.SharedKeys.v44623,
       maskMove1383)]⟩,
     ⟨(blockIndex 148), (blockIndex 271), mark148, mark271, template416, [
       (EN.Certificate.SharedKeys.v44432, maskMove611), (EN.Certificate.SharedKeys.v44662,
       maskMove1387)]⟩,
     ⟨(blockIndex 148), (blockIndex 272), mark148, mark272, template416, [
       (EN.Certificate.SharedKeys.v44420, maskMove611), (EN.Certificate.SharedKeys.v44654,
       maskMove1386)]⟩,
     ⟨(blockIndex 148), (blockIndex 273), mark148, mark273, template416, [
       (EN.Certificate.SharedKeys.v44440, maskMove611), (EN.Certificate.SharedKeys.v44668,
       maskMove1387)]⟩,
     ⟨(blockIndex 148), (blockIndex 274), mark148, mark274, template416, [
       (EN.Certificate.SharedKeys.v44410, maskMove611), (EN.Certificate.SharedKeys.v44640,
       maskMove1389)]⟩,
     ⟨(blockIndex 148), (blockIndex 275), mark148, mark275, template416, [
       (EN.Certificate.SharedKeys.v44467, maskMove611), (EN.Certificate.SharedKeys.v44675,
       maskMove1388)]⟩,
     ⟨(blockIndex 148), (blockIndex 276), mark148, mark276, template416, [
       (EN.Certificate.SharedKeys.v44470, maskMove611), (EN.Certificate.SharedKeys.v44677,
       maskMove1389)]⟩,
     ⟨(blockIndex 148), (blockIndex 277), mark148, mark277, template416, [
       (EN.Certificate.SharedKeys.v44462, maskMove611), (EN.Certificate.SharedKeys.v44676,
       maskMove1386)]⟩,
     ⟨(blockIndex 148), (blockIndex 278), mark148, mark278, template416, [
       (EN.Certificate.SharedKeys.v44447, maskMove611), (EN.Certificate.SharedKeys.v44653,
       maskMove1388)]⟩,
     ⟨(blockIndex 148), (blockIndex 279), mark148, mark279, template416, [
       (EN.Certificate.SharedKeys.v44453, maskMove611), (EN.Certificate.SharedKeys.v44661,
       maskMove1389)]⟩,
     ⟨(blockIndex 148), (blockIndex 280), mark148, mark280, template416, [
       (EN.Certificate.SharedKeys.v44458, maskMove611), (EN.Certificate.SharedKeys.v44667,
       maskMove1389)]⟩,
     ⟨(blockIndex 148), (blockIndex 281), mark148, mark281, template417, [
       (EN.Certificate.SharedKeys.v44608, maskMove614), (EN.Certificate.SharedKeys.v44704,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 282), mark148, mark282, template417, [
       (EN.Certificate.SharedKeys.v44610, maskMove615), (EN.Certificate.SharedKeys.v44706,
       maskMove1396)]⟩,
     ⟨(blockIndex 148), (blockIndex 283), mark148, mark283, template417, [
       (EN.Certificate.SharedKeys.v44624, maskMove614), (EN.Certificate.SharedKeys.v44709,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 284), mark148, mark284, template417, [
       (EN.Certificate.SharedKeys.v44627, maskMove616), (EN.Certificate.SharedKeys.v44712,
       maskMove1394)]⟩,
     ⟨(blockIndex 148), (blockIndex 285), mark148, mark285, template417, [
       (EN.Certificate.SharedKeys.v44630, maskMove614), (EN.Certificate.SharedKeys.v44713,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 286), mark148, mark286, template417, [
       (EN.Certificate.SharedKeys.v44607, maskMove616), (EN.Certificate.SharedKeys.v44686,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 287), mark148, mark287, template417, [
       (EN.Certificate.SharedKeys.v44632, maskMove615), (EN.Certificate.SharedKeys.v44714,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 288), mark148, mark288, template417, [
       (EN.Certificate.SharedKeys.v44609, maskMove617), (EN.Certificate.SharedKeys.v44688,
       maskMove1396)]⟩,
     ⟨(blockIndex 148), (blockIndex 289), mark148, mark289, template417, [
       (EN.Certificate.SharedKeys.v44617, maskMove616), (EN.Certificate.SharedKeys.v44694,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 290), mark148, mark290, template417, [
       (EN.Certificate.SharedKeys.v44623, maskMove616), (EN.Certificate.SharedKeys.v44699,
       maskMove1395)]⟩,
     ⟨(blockIndex 148), (blockIndex 291), mark148, mark291, template418, [
       (EN.Certificate.SharedKeys.v44652, maskMove620), (EN.Certificate.SharedKeys.v44750,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 292), mark148, mark292, template418, [
       (EN.Certificate.SharedKeys.v44654, maskMove621), (EN.Certificate.SharedKeys.v44752,
       maskMove1404)]⟩,
     ⟨(blockIndex 148), (blockIndex 293), mark148, mark293, template418, [
       (EN.Certificate.SharedKeys.v44668, maskMove620), (EN.Certificate.SharedKeys.v44755,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 294), mark148, mark294, template418, [
       (EN.Certificate.SharedKeys.v44640, maskMove622), (EN.Certificate.SharedKeys.v44723,
       maskMove1403)]⟩] (by checked_rfl)

end Representatives17792

namespace Representatives17824


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 295), mark148, mark295, template418, [
      (EN.Certificate.SharedKeys.v44671, maskMove622), (EN.Certificate.SharedKeys.v44758,
      maskMove1402)]⟩,
     ⟨(blockIndex 148), (blockIndex 296), mark148, mark296, template418, [
       (EN.Certificate.SharedKeys.v44674, maskMove620), (EN.Certificate.SharedKeys.v44759,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 297), mark148, mark297, template418, [
       (EN.Certificate.SharedKeys.v44651, maskMove622), (EN.Certificate.SharedKeys.v44732,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 298), mark148, mark298, template418, [
       (EN.Certificate.SharedKeys.v44676, maskMove621), (EN.Certificate.SharedKeys.v44760,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 299), mark148, mark299, template418, [
       (EN.Certificate.SharedKeys.v44653, maskMove623), (EN.Certificate.SharedKeys.v44734,
       maskMove1404)]⟩,
     ⟨(blockIndex 148), (blockIndex 300), mark148, mark300, template418, [
       (EN.Certificate.SharedKeys.v44661, maskMove622), (EN.Certificate.SharedKeys.v44740,
       maskMove1403)]⟩,
     ⟨(blockIndex 148), (blockIndex 301), mark148, mark301, template418, [
       (EN.Certificate.SharedKeys.v44667, maskMove622), (EN.Certificate.SharedKeys.v44745,
       maskMove1403)]⟩,
     ⟨(blockIndex 151), (blockIndex 151), mark151, mark151, template401, [
       (EN.Certificate.SharedKeys.v38105, maskMove274), (EN.Certificate.SharedKeys.v43719,
       maskMove1033)]⟩,
     ⟨(blockIndex 151), (blockIndex 152), mark151, mark152, template402, [
       (EN.Certificate.SharedKeys.v12175, maskMove33)]⟩,
     ⟨(blockIndex 151), (blockIndex 153), mark151, mark153, template403, [
       (EN.Certificate.SharedKeys.v37870, maskMove392), (EN.Certificate.SharedKeys.v38635,
       maskMove1140)]⟩,
     ⟨(blockIndex 151), (blockIndex 156), mark151, mark156, template402, [
       (EN.Certificate.SharedKeys.v12193, maskMove35)]⟩,
     ⟨(blockIndex 151), (blockIndex 157), mark151, mark157, template403, [
       (EN.Certificate.SharedKeys.v37856, maskMove394), (EN.Certificate.SharedKeys.v38632,
       maskMove1140)]⟩,
     ⟨(blockIndex 151), (blockIndex 158), mark151, mark158, template402, [
       (EN.Certificate.SharedKeys.v12218, maskMove32)]⟩,
     ⟨(blockIndex 151), (blockIndex 159), mark151, mark159, template403, [
       (EN.Certificate.SharedKeys.v37866, maskMove391), (EN.Certificate.SharedKeys.v38634,
       maskMove1140)]⟩,
     ⟨(blockIndex 151), (blockIndex 160), mark151, mark160, template402, [
       (EN.Certificate.SharedKeys.v12230, maskMove33)]⟩,
     ⟨(blockIndex 151), (blockIndex 161), mark151, mark161, template403, [
       (EN.Certificate.SharedKeys.v37872, maskMove392), (EN.Certificate.SharedKeys.v38636,
       maskMove1140)]⟩,
     ⟨(blockIndex 151), (blockIndex 164), mark151, mark164, template403, [
       (EN.Certificate.SharedKeys.v37860, maskMove394), (EN.Certificate.SharedKeys.v38633,
       maskMove1140)]⟩,
     ⟨(blockIndex 151), (blockIndex 165), mark151, mark165, template404, [
       (EN.Certificate.SharedKeys.v43788, maskMove403), (EN.Certificate.SharedKeys.v43998,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 167), mark151, mark167, template404, [
       (EN.Certificate.SharedKeys.v43781, maskMove406), (EN.Certificate.SharedKeys.v44006,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 168), mark151, mark168, template404, [
       (EN.Certificate.SharedKeys.v43781, maskMove407), (EN.Certificate.SharedKeys.v43979,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 169), mark151, mark169, template404, [
       (EN.Certificate.SharedKeys.v43795, maskMove401), (EN.Certificate.SharedKeys.v44027,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 170), mark151, mark170, template404, [
       (EN.Certificate.SharedKeys.v43797, maskMove403), (EN.Certificate.SharedKeys.v44028,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 172), mark151, mark172, template404, [
       (EN.Certificate.SharedKeys.v43791, maskMove406), (EN.Certificate.SharedKeys.v44017,
       maskMove1144)]⟩,
     ⟨(blockIndex 151), (blockIndex 173), mark151, mark173, template405, [
       (EN.Certificate.SharedKeys.v38629, maskMove411), (EN.Certificate.SharedKeys.v41517,
       maskMove1148)]⟩,
     ⟨(blockIndex 151), (blockIndex 174), mark151, mark174, template405, [
       (EN.Certificate.SharedKeys.v38658, maskMove410), (EN.Certificate.SharedKeys.v41532,
       maskMove1149)]⟩,
     ⟨(blockIndex 151), (blockIndex 175), mark151, mark175, template405, [
       (EN.Certificate.SharedKeys.v38647, maskMove411), (EN.Certificate.SharedKeys.v41534,
       maskMove1149)]⟩,
     ⟨(blockIndex 151), (blockIndex 176), mark151, mark176, template405, [
       (EN.Certificate.SharedKeys.v38621, maskMove410), (EN.Certificate.SharedKeys.v41507,
       maskMove1148)]⟩,
     ⟨(blockIndex 151), (blockIndex 177), mark151, mark177, template405, [
       (EN.Certificate.SharedKeys.v38636, maskMove411), (EN.Certificate.SharedKeys.v41531,
       maskMove1148)]⟩,
     ⟨(blockIndex 151), (blockIndex 178), mark151, mark178, template405, [
       (EN.Certificate.SharedKeys.v38642, maskMove411), (EN.Certificate.SharedKeys.v41525,
       maskMove1148)]⟩,
     ⟨(blockIndex 151), (blockIndex 179), mark151, mark179, template405, [
       (EN.Certificate.SharedKeys.v38660, maskMove410), (EN.Certificate.SharedKeys.v41533,
       maskMove1149)]⟩,
     ⟨(blockIndex 151), (blockIndex 180), mark151, mark180, template405, [
       (EN.Certificate.SharedKeys.v38651, maskMove411), (EN.Certificate.SharedKeys.v41535,
       maskMove1149)]⟩,
     ⟨(blockIndex 151), (blockIndex 181), mark151, mark181, template406, [
       (EN.Certificate.SharedKeys.v43990, maskMove415), (EN.Certificate.SharedKeys.v44250,
       maskMove1152)]⟩] (by checked_rfl)

end Representatives17824

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17856


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 182), mark151, mark182, template406, [
      (EN.Certificate.SharedKeys.v44001, maskMove414), (EN.Certificate.SharedKeys.v44258,
      maskMove1153)]⟩,
     ⟨(blockIndex 151), (blockIndex 183), mark151, mark183, template406, [
       (EN.Certificate.SharedKeys.v44008, maskMove415), (EN.Certificate.SharedKeys.v44265,
       maskMove1153)]⟩,
     ⟨(blockIndex 151), (blockIndex 184), mark151, mark184, template406, [
       (EN.Certificate.SharedKeys.v43981, maskMove415), (EN.Certificate.SharedKeys.v44237,
       maskMove1153)]⟩,
     ⟨(blockIndex 151), (blockIndex 185), mark151, mark185, template406, [
       (EN.Certificate.SharedKeys.v44025, maskMove414), (EN.Certificate.SharedKeys.v44288,
       maskMove1152)]⟩,
     ⟨(blockIndex 151), (blockIndex 186), mark151, mark186, template406, [
       (EN.Certificate.SharedKeys.v44028, maskMove415), (EN.Certificate.SharedKeys.v44291,
       maskMove1152)]⟩,
     ⟨(blockIndex 151), (blockIndex 187), mark151, mark187, template406, [
       (EN.Certificate.SharedKeys.v44014, maskMove415), (EN.Certificate.SharedKeys.v44274,
       maskMove1152)]⟩,
     ⟨(blockIndex 151), (blockIndex 188), mark151, mark188, template406, [
       (EN.Certificate.SharedKeys.v44032, maskMove414), (EN.Certificate.SharedKeys.v44292,
       maskMove1153)]⟩,
     ⟨(blockIndex 151), (blockIndex 189), mark151, mark189, template406, [
       (EN.Certificate.SharedKeys.v44019, maskMove415), (EN.Certificate.SharedKeys.v44279,
       maskMove1153)]⟩,
     ⟨(blockIndex 151), (blockIndex 207), mark151, mark207, template409, [
       (EN.Certificate.SharedKeys.v41519, maskMove454), (EN.Certificate.SharedKeys.v42907,
       maskMove1200)]⟩,
     ⟨(blockIndex 151), (blockIndex 209), mark151, mark209, template409, [
       (EN.Certificate.SharedKeys.v41541, maskMove454), (EN.Certificate.SharedKeys.v42912,
       maskMove1202)]⟩,
     ⟨(blockIndex 151), (blockIndex 210), mark151, mark210, template409, [
       (EN.Certificate.SharedKeys.v41497, maskMove454), (EN.Certificate.SharedKeys.v42900,
       maskMove1199)]⟩,
     ⟨(blockIndex 151), (blockIndex 211), mark151, mark211, template409, [
       (EN.Certificate.SharedKeys.v41533, maskMove454), (EN.Certificate.SharedKeys.v42911,
       maskMove1200)]⟩,
     ⟨(blockIndex 151), (blockIndex 212), mark151, mark212, template409, [
       (EN.Certificate.SharedKeys.v41527, maskMove454), (EN.Certificate.SharedKeys.v42907,
       maskMove1204)]⟩,
     ⟨(blockIndex 151), (blockIndex 215), mark151, mark215, template409, [
       (EN.Certificate.SharedKeys.v41542, maskMove454), (EN.Certificate.SharedKeys.v42912,
       maskMove1206)]⟩,
     ⟨(blockIndex 151), (blockIndex 216), mark151, mark216, template410, [
       (EN.Certificate.SharedKeys.v44251, maskMove464), (EN.Certificate.SharedKeys.v44587,
       maskMove1210)]⟩,
     ⟨(blockIndex 151), (blockIndex 218), mark151, mark218, template410, [
       (EN.Certificate.SharedKeys.v44266, maskMove464), (EN.Certificate.SharedKeys.v44591,
       maskMove1212)]⟩,
     ⟨(blockIndex 151), (blockIndex 219), mark151, mark219, template410, [
       (EN.Certificate.SharedKeys.v44238, maskMove464), (EN.Certificate.SharedKeys.v44577,
       maskMove1212)]⟩,
     ⟨(blockIndex 151), (blockIndex 220), mark151, mark220, template410, [
       (EN.Certificate.SharedKeys.v44284, maskMove464), (EN.Certificate.SharedKeys.v44595,
       maskMove1209)]⟩,
     ⟨(blockIndex 151), (blockIndex 221), mark151, mark221, template410, [
       (EN.Certificate.SharedKeys.v44292, maskMove464), (EN.Certificate.SharedKeys.v44597,
       maskMove1210)]⟩,
     ⟨(blockIndex 151), (blockIndex 222), mark151, mark222, template410, [
       (EN.Certificate.SharedKeys.v44275, maskMove464), (EN.Certificate.SharedKeys.v44587,
       maskMove1214)]⟩,
     ⟨(blockIndex 151), (blockIndex 225), mark151, mark225, template410, [
       (EN.Certificate.SharedKeys.v44280, maskMove464), (EN.Certificate.SharedKeys.v44591,
       maskMove1216)]⟩,
     ⟨(blockIndex 151), (blockIndex 226), mark151, mark226, template411, [
       (EN.Certificate.SharedKeys.v44039, maskMove565), (EN.Certificate.SharedKeys.v44355,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 228), mark151, mark228, template411, [
       (EN.Certificate.SharedKeys.v44036, maskMove565), (EN.Certificate.SharedKeys.v44365,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 229), mark151, mark229, template411, [
       (EN.Certificate.SharedKeys.v44041, maskMove565), (EN.Certificate.SharedKeys.v44390,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 230), mark151, mark230, template411, [
       (EN.Certificate.SharedKeys.v44034, maskMove563), (EN.Certificate.SharedKeys.v44389,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 232), mark151, mark232, template411, [
       (EN.Certificate.SharedKeys.v44035, maskMove565), (EN.Certificate.SharedKeys.v44378,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 233), mark151, mark233, template411, [
       (EN.Certificate.SharedKeys.v44037, maskMove565), (EN.Certificate.SharedKeys.v44383,
       maskMove1325)]⟩,
     ⟨(blockIndex 151), (blockIndex 234), mark151, mark234, template412, [
       (EN.Certificate.SharedKeys.v44063, maskMove569), (EN.Certificate.SharedKeys.v44427,
       maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 236), mark151, mark236, template412, [
       (EN.Certificate.SharedKeys.v44069, maskMove571), (EN.Certificate.SharedKeys.v44437,
       maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 237), mark151, mark237, template412, [
       (EN.Certificate.SharedKeys.v44055, maskMove571), (EN.Certificate.SharedKeys.v44407,
       maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 238), mark151, mark238, template412, [
       (EN.Certificate.SharedKeys.v44081, maskMove571), (EN.Certificate.SharedKeys.v44462,
       maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 239), mark151, mark239, template412, [
       (EN.Certificate.SharedKeys.v44079, maskMove569), (EN.Certificate.SharedKeys.v44461,
       maskMove1333)]⟩] (by checked_rfl)

end Representatives17856

namespace Representatives17888


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 241), mark151, mark241, template412, [
      (EN.Certificate.SharedKeys.v44073, maskMove571), (EN.Certificate.SharedKeys.v44450,
      maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 242), mark151, mark242, template412, [
       (EN.Certificate.SharedKeys.v44076, maskMove571), (EN.Certificate.SharedKeys.v44455,
       maskMove1333)]⟩,
     ⟨(blockIndex 151), (blockIndex 243), mark151, mark243, template413, [
       (EN.Certificate.SharedKeys.v44347, maskMove575), (EN.Certificate.SharedKeys.v44609,
       maskMove1337)]⟩,
     ⟨(blockIndex 151), (blockIndex 244), mark151, mark244, template413, [
       (EN.Certificate.SharedKeys.v44359, maskMove574), (EN.Certificate.SharedKeys.v44617,
       maskMove1338)]⟩,
     ⟨(blockIndex 151), (blockIndex 245), mark151, mark245, template413, [
       (EN.Certificate.SharedKeys.v44367, maskMove575), (EN.Certificate.SharedKeys.v44623,
       maskMove1338)]⟩,
     ⟨(blockIndex 151), (blockIndex 246), mark151, mark246, template413, [
       (EN.Certificate.SharedKeys.v44394, maskMove574), (EN.Certificate.SharedKeys.v44632,
       maskMove1338)]⟩,
     ⟨(blockIndex 151), (blockIndex 247), mark151, mark247, template413, [
       (EN.Certificate.SharedKeys.v44389, maskMove575), (EN.Certificate.SharedKeys.v44631,
       maskMove1337)]⟩,
     ⟨(blockIndex 151), (blockIndex 248), mark151, mark248, template413, [
       (EN.Certificate.SharedKeys.v44374, maskMove575), (EN.Certificate.SharedKeys.v44610,
       maskMove1339)]⟩,
     ⟨(blockIndex 151), (blockIndex 249), mark151, mark249, template413, [
       (EN.Certificate.SharedKeys.v44397, maskMove574), (EN.Certificate.SharedKeys.v44633,
       maskMove1338)]⟩,
     ⟨(blockIndex 151), (blockIndex 250), mark151, mark250, template413, [
       (EN.Certificate.SharedKeys.v44380, maskMove575), (EN.Certificate.SharedKeys.v44618,
       maskMove1340)]⟩,
     ⟨(blockIndex 151), (blockIndex 251), mark151, mark251, template413, [
       (EN.Certificate.SharedKeys.v44385, maskMove575), (EN.Certificate.SharedKeys.v44624,
       maskMove1340)]⟩,
     ⟨(blockIndex 151), (blockIndex 252), mark151, mark252, template414, [
       (EN.Certificate.SharedKeys.v44419, maskMove579), (EN.Certificate.SharedKeys.v44653,
       maskMove1343)]⟩,
     ⟨(blockIndex 151), (blockIndex 253), mark151, mark253, template414, [
       (EN.Certificate.SharedKeys.v44431, maskMove578), (EN.Certificate.SharedKeys.v44661,
       maskMove1344)]⟩,
     ⟨(blockIndex 151), (blockIndex 254), mark151, mark254, template414, [
       (EN.Certificate.SharedKeys.v44439, maskMove579), (EN.Certificate.SharedKeys.v44667,
       maskMove1344)]⟩,
     ⟨(blockIndex 151), (blockIndex 255), mark151, mark255, template414, [
       (EN.Certificate.SharedKeys.v44409, maskMove579), (EN.Certificate.SharedKeys.v44640,
       maskMove1344)]⟩,
     ⟨(blockIndex 151), (blockIndex 256), mark151, mark256, template414, [
       (EN.Certificate.SharedKeys.v44466, maskMove578), (EN.Certificate.SharedKeys.v44676,
       maskMove1344)]⟩,
     ⟨(blockIndex 151), (blockIndex 257), mark151, mark257, template414, [
       (EN.Certificate.SharedKeys.v44461, maskMove579), (EN.Certificate.SharedKeys.v44675,
       maskMove1343)]⟩,
     ⟨(blockIndex 151), (blockIndex 258), mark151, mark258, template414, [
       (EN.Certificate.SharedKeys.v44446, maskMove579), (EN.Certificate.SharedKeys.v44654,
       maskMove1345)]⟩,
     ⟨(blockIndex 151), (blockIndex 259), mark151, mark259, template414, [
       (EN.Certificate.SharedKeys.v44469, maskMove578), (EN.Certificate.SharedKeys.v44677,
       maskMove1344)]⟩,
     ⟨(blockIndex 151), (blockIndex 260), mark151, mark260, template414, [
       (EN.Certificate.SharedKeys.v44452, maskMove579), (EN.Certificate.SharedKeys.v44662,
       maskMove1346)]⟩,
     ⟨(blockIndex 151), (blockIndex 261), mark151, mark261, template414, [
       (EN.Certificate.SharedKeys.v44457, maskMove579), (EN.Certificate.SharedKeys.v44668,
       maskMove1346)]⟩,
     ⟨(blockIndex 151), (blockIndex 281), mark151, mark281, template417, [
       (EN.Certificate.SharedKeys.v44611, maskMove614), (EN.Certificate.SharedKeys.v44707,
       maskMove1395)]⟩,
     ⟨(blockIndex 151), (blockIndex 283), mark151, mark283, template417, [
       (EN.Certificate.SharedKeys.v44625, maskMove614), (EN.Certificate.SharedKeys.v44710,
       maskMove1397)]⟩,
     ⟨(blockIndex 151), (blockIndex 284), mark151, mark284, template417, [
       (EN.Certificate.SharedKeys.v44628, maskMove614), (EN.Certificate.SharedKeys.v44714,
       maskMove1394)]⟩,
     ⟨(blockIndex 151), (blockIndex 285), mark151, mark285, template417, [
       (EN.Certificate.SharedKeys.v44633, maskMove614), (EN.Certificate.SharedKeys.v44716,
       maskMove1395)]⟩,
     ⟨(blockIndex 151), (blockIndex 286), mark151, mark286, template417, [
       (EN.Certificate.SharedKeys.v44611, maskMove616), (EN.Certificate.SharedKeys.v44689,
       maskMove1395)]⟩,
     ⟨(blockIndex 151), (blockIndex 289), mark151, mark289, template417, [
       (EN.Certificate.SharedKeys.v44619, maskMove616), (EN.Certificate.SharedKeys.v44695,
       maskMove1397)]⟩,
     ⟨(blockIndex 151), (blockIndex 290), mark151, mark290, template417, [
       (EN.Certificate.SharedKeys.v44625, maskMove616), (EN.Certificate.SharedKeys.v44700,
       maskMove1397)]⟩,
     ⟨(blockIndex 151), (blockIndex 291), mark151, mark291, template418, [
       (EN.Certificate.SharedKeys.v44655, maskMove620), (EN.Certificate.SharedKeys.v44753,
       maskMove1403)]⟩,
     ⟨(blockIndex 151), (blockIndex 293), mark151, mark293, template418, [
       (EN.Certificate.SharedKeys.v44669, maskMove620), (EN.Certificate.SharedKeys.v44756,
       maskMove1405)]⟩,
     ⟨(blockIndex 151), (blockIndex 294), mark151, mark294, template418, [
       (EN.Certificate.SharedKeys.v44641, maskMove620), (EN.Certificate.SharedKeys.v44724,
       maskMove1405)]⟩,
     ⟨(blockIndex 151), (blockIndex 295), mark151, mark295, template418, [
       (EN.Certificate.SharedKeys.v44672, maskMove620), (EN.Certificate.SharedKeys.v44760,
       maskMove1402)]⟩] (by checked_rfl)

end Representatives17888

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 111), mark11, mark111, template87, [
      (EN.Certificate.SharedKeys.v17884, maskMove141), (EN.Certificate.SharedKeys.v23053,
      maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 112), mark11, mark112, template87, [
       (EN.Certificate.SharedKeys.v17883, maskMove141), (EN.Certificate.SharedKeys.v23052,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 113), mark11, mark113, template87, [
       (EN.Certificate.SharedKeys.v17884, maskMove143), (EN.Certificate.SharedKeys.v23049,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 114), mark11, mark114, template87, [
       (EN.Certificate.SharedKeys.v17885, maskMove141), (EN.Certificate.SharedKeys.v23054,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 115), mark11, mark115, template87, [
       (EN.Certificate.SharedKeys.v17885, maskMove143), (EN.Certificate.SharedKeys.v23050,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 133), mark11, mark133, template90, [
       (EN.Certificate.SharedKeys.v21574, maskMove173), (EN.Certificate.SharedKeys.v23331,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 135), mark11, mark135, template90, [
       (EN.Certificate.SharedKeys.v21579, maskMove173), (EN.Certificate.SharedKeys.v23346,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 136), mark11, mark136, template90, [
       (EN.Certificate.SharedKeys.v21581, maskMove173), (EN.Certificate.SharedKeys.v23350,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 137), mark11, mark137, template90, [
       (EN.Certificate.SharedKeys.v21582, maskMove173), (EN.Certificate.SharedKeys.v23351,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 138), mark11, mark138, template90, [
       (EN.Certificate.SharedKeys.v21582, maskMove175), (EN.Certificate.SharedKeys.v23347,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 141), mark11, mark141, template90, [
       (EN.Certificate.SharedKeys.v21583, maskMove173), (EN.Certificate.SharedKeys.v23348,
       maskMove909)]⟩,
     ⟨(blockIndex 11), (blockIndex 142), mark11, mark142, template91, [
       (EN.Certificate.SharedKeys.v21595, maskMove178), (EN.Certificate.SharedKeys.v23382,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 144), mark11, mark144, template91, [
       (EN.Certificate.SharedKeys.v21600, maskMove178), (EN.Certificate.SharedKeys.v23397,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 145), mark11, mark145, template91, [
       (EN.Certificate.SharedKeys.v21595, maskMove183), (EN.Certificate.SharedKeys.v23373,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 146), mark11, mark146, template91, [
       (EN.Certificate.SharedKeys.v21602, maskMove178), (EN.Certificate.SharedKeys.v23401,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 147), mark11, mark147, template91, [
       (EN.Certificate.SharedKeys.v21603, maskMove178), (EN.Certificate.SharedKeys.v23402,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 148), mark11, mark148, template91, [
       (EN.Certificate.SharedKeys.v21602, maskMove180), (EN.Certificate.SharedKeys.v23398,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 151), mark11, mark151, template91, [
       (EN.Certificate.SharedKeys.v21603, maskMove183), (EN.Certificate.SharedKeys.v23399,
       maskMove911)]⟩,
     ⟨(blockIndex 11), (blockIndex 152), mark11, mark152, template92, [
       (EN.Certificate.SharedKeys.v04573, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 153), mark11, mark153, template93, [
       (EN.Certificate.SharedKeys.v21644, maskMove276), (EN.Certificate.SharedKeys.v23528,
       maskMove1034)]⟩,
     ⟨(blockIndex 11), (blockIndex 156), mark11, mark156, template92, [
       (EN.Certificate.SharedKeys.v04598, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 157), mark11, mark157, template93, [
       (EN.Certificate.SharedKeys.v21643, maskMove276), (EN.Certificate.SharedKeys.v23533,
       maskMove1034)]⟩,
     ⟨(blockIndex 11), (blockIndex 158), mark11, mark158, template92, [
       (EN.Certificate.SharedKeys.v04609, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 159), mark11, mark159, template93, [
       (EN.Certificate.SharedKeys.v21647, maskMove276), (EN.Certificate.SharedKeys.v23537,
       maskMove1034)]⟩,
     ⟨(blockIndex 11), (blockIndex 160), mark11, mark160, template92, [
       (EN.Certificate.SharedKeys.v04615, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 161), mark11, mark161, template93, [
       (EN.Certificate.SharedKeys.v21648, maskMove276), (EN.Certificate.SharedKeys.v23538,
       maskMove1034)]⟩,
     ⟨(blockIndex 11), (blockIndex 164), mark11, mark164, template93, [
       (EN.Certificate.SharedKeys.v21646, maskMove276), (EN.Certificate.SharedKeys.v23535,
       maskMove1034)]⟩,
     ⟨(blockIndex 11), (blockIndex 165), mark11, mark165, template94, [
       (EN.Certificate.SharedKeys.v21709, maskMove278), (EN.Certificate.SharedKeys.v23555,
       maskMove1037)]⟩,
     ⟨(blockIndex 11), (blockIndex 167), mark11, mark167, template94, [
       (EN.Certificate.SharedKeys.v21708, maskMove278), (EN.Certificate.SharedKeys.v23560,
       maskMove1037)]⟩,
     ⟨(blockIndex 11), (blockIndex 168), mark11, mark168, template94, [
       (EN.Certificate.SharedKeys.v21710, maskMove278), (EN.Certificate.SharedKeys.v23549,
       maskMove1037)]⟩,
     ⟨(blockIndex 11), (blockIndex 169), mark11, mark169, template94, [
       (EN.Certificate.SharedKeys.v21713, maskMove278), (EN.Certificate.SharedKeys.v23564,
       maskMove1037)]⟩,
     ⟨(blockIndex 11), (blockIndex 170), mark11, mark170, template94, [
       (EN.Certificate.SharedKeys.v21714, maskMove278), (EN.Certificate.SharedKeys.v23565,
       maskMove1037)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 172), mark11, mark172, template94, [
      (EN.Certificate.SharedKeys.v21712, maskMove278), (EN.Certificate.SharedKeys.v23562,
      maskMove1037)]⟩,
     ⟨(blockIndex 11), (blockIndex 173), mark11, mark173, template95, [
       (EN.Certificate.SharedKeys.v22228, maskMove287), (EN.Certificate.SharedKeys.v23691,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 174), mark11, mark174, template95, [
       (EN.Certificate.SharedKeys.v22236, maskMove287), (EN.Certificate.SharedKeys.v23698,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 175), mark11, mark175, template95, [
       (EN.Certificate.SharedKeys.v22243, maskMove287), (EN.Certificate.SharedKeys.v23704,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 176), mark11, mark176, template95, [
       (EN.Certificate.SharedKeys.v22247, maskMove287), (EN.Certificate.SharedKeys.v23709,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 177), mark11, mark177, template95, [
       (EN.Certificate.SharedKeys.v22248, maskMove287), (EN.Certificate.SharedKeys.v23710,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 178), mark11, mark178, template95, [
       (EN.Certificate.SharedKeys.v22245, maskMove287), (EN.Certificate.SharedKeys.v23706,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 179), mark11, mark179, template95, [
       (EN.Certificate.SharedKeys.v22249, maskMove287), (EN.Certificate.SharedKeys.v23711,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 180), mark11, mark180, template95, [
       (EN.Certificate.SharedKeys.v22246, maskMove287), (EN.Certificate.SharedKeys.v23707,
       maskMove1044)]⟩,
     ⟨(blockIndex 11), (blockIndex 181), mark11, mark181, template96, [
       (EN.Certificate.SharedKeys.v22283, maskMove288), (EN.Certificate.SharedKeys.v23739,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 182), mark11, mark182, template96, [
       (EN.Certificate.SharedKeys.v22291, maskMove288), (EN.Certificate.SharedKeys.v23746,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 183), mark11, mark183, template96, [
       (EN.Certificate.SharedKeys.v22298, maskMove288), (EN.Certificate.SharedKeys.v23752,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 184), mark11, mark184, template96, [
       (EN.Certificate.SharedKeys.v22274, maskMove288), (EN.Certificate.SharedKeys.v23731,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 185), mark11, mark185, template96, [
       (EN.Certificate.SharedKeys.v22302, maskMove288), (EN.Certificate.SharedKeys.v23757,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 186), mark11, mark186, template96, [
       (EN.Certificate.SharedKeys.v22303, maskMove288), (EN.Certificate.SharedKeys.v23758,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 187), mark11, mark187, template96, [
       (EN.Certificate.SharedKeys.v22300, maskMove288), (EN.Certificate.SharedKeys.v23754,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 188), mark11, mark188, template96, [
       (EN.Certificate.SharedKeys.v22304, maskMove288), (EN.Certificate.SharedKeys.v23759,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 189), mark11, mark189, template96, [
       (EN.Certificate.SharedKeys.v22301, maskMove288), (EN.Certificate.SharedKeys.v23755,
       maskMove1046)]⟩,
     ⟨(blockIndex 11), (blockIndex 207), mark11, mark207, template99, [
       (EN.Certificate.SharedKeys.v22811, maskMove322), (EN.Certificate.SharedKeys.v23915,
       maskMove1074)]⟩,
     ⟨(blockIndex 11), (blockIndex 209), mark11, mark209, template99, [
       (EN.Certificate.SharedKeys.v22819, maskMove322), (EN.Certificate.SharedKeys.v23922,
       maskMove1074)]⟩,
     ⟨(blockIndex 11), (blockIndex 210), mark11, mark210, template99, [
       (EN.Certificate.SharedKeys.v22823, maskMove322), (EN.Certificate.SharedKeys.v23926,
       maskMove1074)]⟩,
     ⟨(blockIndex 11), (blockIndex 211), mark11, mark211, template99, [
       (EN.Certificate.SharedKeys.v22824, maskMove322), (EN.Certificate.SharedKeys.v23927,
       maskMove1074)]⟩,
     ⟨(blockIndex 11), (blockIndex 212), mark11, mark212, template99, [
       (EN.Certificate.SharedKeys.v22821, maskMove322), (EN.Certificate.SharedKeys.v23918,
       maskMove1077)]⟩,
     ⟨(blockIndex 11), (blockIndex 215), mark11, mark215, template99, [
       (EN.Certificate.SharedKeys.v22822, maskMove322), (EN.Certificate.SharedKeys.v23924,
       maskMove1074)]⟩,
     ⟨(blockIndex 11), (blockIndex 216), mark11, mark216, template100, [
       (EN.Certificate.SharedKeys.v22853, maskMove324), (EN.Certificate.SharedKeys.v23939,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 218), mark11, mark218, template100, [
       (EN.Certificate.SharedKeys.v22861, maskMove324), (EN.Certificate.SharedKeys.v23946,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 219), mark11, mark219, template100, [
       (EN.Certificate.SharedKeys.v22845, maskMove324), (EN.Certificate.SharedKeys.v23934,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 220), mark11, mark220, template100, [
       (EN.Certificate.SharedKeys.v22865, maskMove324), (EN.Certificate.SharedKeys.v23950,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 221), mark11, mark221, template100, [
       (EN.Certificate.SharedKeys.v22866, maskMove324), (EN.Certificate.SharedKeys.v23951,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 222), mark11, mark222, template100, [
       (EN.Certificate.SharedKeys.v22863, maskMove324), (EN.Certificate.SharedKeys.v23942,
       maskMove1083)]⟩,
     ⟨(blockIndex 11), (blockIndex 225), mark11, mark225, template100, [
       (EN.Certificate.SharedKeys.v22864, maskMove324), (EN.Certificate.SharedKeys.v23948,
       maskMove1080)]⟩,
     ⟨(blockIndex 11), (blockIndex 226), mark11, mark226, template101, [
       (EN.Certificate.SharedKeys.v22328, maskMove466), (EN.Certificate.SharedKeys.v23778,
       maskMove1217)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17920


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 296), mark151, mark296, template418, [
      (EN.Certificate.SharedKeys.v44677, maskMove620), (EN.Certificate.SharedKeys.v44762,
      maskMove1403)]⟩,
     ⟨(blockIndex 151), (blockIndex 297), mark151, mark297, template418, [
       (EN.Certificate.SharedKeys.v44655, maskMove622), (EN.Certificate.SharedKeys.v44735,
       maskMove1403)]⟩,
     ⟨(blockIndex 151), (blockIndex 300), mark151, mark300, template418, [
       (EN.Certificate.SharedKeys.v44663, maskMove622), (EN.Certificate.SharedKeys.v44741,
       maskMove1405)]⟩,
     ⟨(blockIndex 151), (blockIndex 301), mark151, mark301, template418, [
       (EN.Certificate.SharedKeys.v44669, maskMove622), (EN.Certificate.SharedKeys.v44746,
       maskMove1405)]⟩,
     ⟨(blockIndex 152), (blockIndex 152), mark152, mark152, template419, [
       (EN.Certificate.SharedKeys.v02030, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 153), mark152, mark153, template420, [
       (EN.Certificate.SharedKeys.v08622, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 154), mark152, mark154, template419, [
       (EN.Certificate.SharedKeys.v02051, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 155), mark152, mark155, template420, [
       (EN.Certificate.SharedKeys.v08635, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 156), mark152, mark156, template419, [
       (EN.Certificate.SharedKeys.v02067, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 157), mark152, mark157, template420, [
       (EN.Certificate.SharedKeys.v08562, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 158), mark152, mark158, template419, [
       (EN.Certificate.SharedKeys.v02088, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 159), mark152, mark159, template420, [
       (EN.Certificate.SharedKeys.v08608, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 160), mark152, mark160, template419, [
       (EN.Certificate.SharedKeys.v02109, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 161), mark152, mark161, template420, [
       (EN.Certificate.SharedKeys.v08629, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 162), mark152, mark162, template419, [
       (EN.Certificate.SharedKeys.v02130, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 163), mark152, mark163, template420, [
       (EN.Certificate.SharedKeys.v08642, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 164), mark152, mark164, template420, [
       (EN.Certificate.SharedKeys.v08588, maskMove38)]⟩,
     ⟨(blockIndex 152), (blockIndex 165), mark152, mark165, template421, [
       (EN.Certificate.SharedKeys.v12373, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 166), mark152, mark166, template421, [
       (EN.Certificate.SharedKeys.v12379, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 167), mark152, mark167, template421, [
       (EN.Certificate.SharedKeys.v12346, maskMove40)]⟩,
     ⟨(blockIndex 152), (blockIndex 168), mark152, mark168, template421, [
       (EN.Certificate.SharedKeys.v12342, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 169), mark152, mark169, template421, [
       (EN.Certificate.SharedKeys.v12390, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 170), mark152, mark170, template421, [
       (EN.Certificate.SharedKeys.v12396, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 171), mark152, mark171, template421, [
       (EN.Certificate.SharedKeys.v12402, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 172), mark152, mark172, template421, [
       (EN.Certificate.SharedKeys.v12384, maskMove41)]⟩,
     ⟨(blockIndex 152), (blockIndex 173), mark152, mark173, template422, [
       (EN.Certificate.SharedKeys.v09859, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 174), mark152, mark174, template422, [
       (EN.Certificate.SharedKeys.v09880, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 175), mark152, mark175, template422, [
       (EN.Certificate.SharedKeys.v09894, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 176), mark152, mark176, template422, [
       (EN.Certificate.SharedKeys.v09810, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 177), mark152, mark177, template422, [
       (EN.Certificate.SharedKeys.v09873, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 178), mark152, mark178, template422, [
       (EN.Certificate.SharedKeys.v09866, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 179), mark152, mark179, template422, [
       (EN.Certificate.SharedKeys.v09887, maskMove44)]⟩] (by checked_rfl)

end Representatives17920

namespace Representatives17952


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 180), mark152, mark180, template422, [
      (EN.Certificate.SharedKeys.v09901, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 181), mark152, mark181, template423, [
       (EN.Certificate.SharedKeys.v12647, maskMove45)]⟩,
     ⟨(blockIndex 152), (blockIndex 182), mark152, mark182, template423, [
       (EN.Certificate.SharedKeys.v12651, maskMove45)]⟩,
     ⟨(blockIndex 152), (blockIndex 183), mark152, mark183, template423, [
       (EN.Certificate.SharedKeys.v12658, maskMove45)]⟩,
     ⟨(blockIndex 152), (blockIndex 184), mark152, mark184, template423, [
       (EN.Certificate.SharedKeys.v12594, maskMove45)]⟩,
     ⟨(blockIndex 152), (blockIndex 185), mark152, mark185, template423, [
       (EN.Certificate.SharedKeys.v12595, maskMove46)]⟩,
     ⟨(blockIndex 152), (blockIndex 186), mark152, mark186, template423, [
       (EN.Certificate.SharedKeys.v12659, maskMove46)]⟩,
     ⟨(blockIndex 152), (blockIndex 187), mark152, mark187, template423, [
       (EN.Certificate.SharedKeys.v12652, maskMove46)]⟩,
     ⟨(blockIndex 152), (blockIndex 188), mark152, mark188, template423, [
       (EN.Certificate.SharedKeys.v12666, maskMove46)]⟩,
     ⟨(blockIndex 152), (blockIndex 189), mark152, mark189, template423, [
       (EN.Certificate.SharedKeys.v12665, maskMove45)]⟩,
     ⟨(blockIndex 152), (blockIndex 190), mark152, mark190, template424, [
       (EN.Certificate.SharedKeys.v09985, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 191), mark152, mark191, template424, [
       (EN.Certificate.SharedKeys.v09880, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 192), mark152, mark192, template424, [
       (EN.Certificate.SharedKeys.v09999, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 193), mark152, mark193, template424, [
       (EN.Certificate.SharedKeys.v09831, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 194), mark152, mark194, template424, [
       (EN.Certificate.SharedKeys.v09992, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 195), mark152, mark195, template424, [
       (EN.Certificate.SharedKeys.v09957, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 196), mark152, mark196, template424, [
       (EN.Certificate.SharedKeys.v09922, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 197), mark152, mark197, template424, [
       (EN.Certificate.SharedKeys.v10006, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 198), mark152, mark198, template425, [
       (EN.Certificate.SharedKeys.v12672, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 199), mark152, mark199, template425, [
       (EN.Certificate.SharedKeys.v12651, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 200), mark152, mark200, template425, [
       (EN.Certificate.SharedKeys.v12679, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 201), mark152, mark201, template425, [
       (EN.Certificate.SharedKeys.v12601, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 202), mark152, mark202, template425, [
       (EN.Certificate.SharedKeys.v12616, maskMove49)]⟩,
     ⟨(blockIndex 152), (blockIndex 203), mark152, mark203, template425, [
       (EN.Certificate.SharedKeys.v12704, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 204), mark152, mark204, template425, [
       (EN.Certificate.SharedKeys.v12697, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 205), mark152, mark205, template425, [
       (EN.Certificate.SharedKeys.v12686, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 206), mark152, mark206, template425, [
       (EN.Certificate.SharedKeys.v12690, maskMove48)]⟩,
     ⟨(blockIndex 152), (blockIndex 207), mark152, mark207, template426, [
       (EN.Certificate.SharedKeys.v10999, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 208), mark152, mark208, template426, [
       (EN.Certificate.SharedKeys.v11019, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 209), mark152, mark209, template426, [
       (EN.Certificate.SharedKeys.v11037, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 210), mark152, mark210, template426, [
       (EN.Certificate.SharedKeys.v10980, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 211), mark152, mark211, template426, [
       (EN.Certificate.SharedKeys.v11012, maskMove50)]⟩] (by checked_rfl)

end Representatives17952

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17984


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 212), mark152, mark212, template426, [
      (EN.Certificate.SharedKeys.v11005, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 213), mark152, mark213, template426, [
       (EN.Certificate.SharedKeys.v11030, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 214), mark152, mark214, template426, [
       (EN.Certificate.SharedKeys.v11024, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 215), mark152, mark215, template426, [
       (EN.Certificate.SharedKeys.v11044, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 216), mark152, mark216, template427, [
       (EN.Certificate.SharedKeys.v13417, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 217), mark152, mark217, template427, [
       (EN.Certificate.SharedKeys.v13421, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 218), mark152, mark218, template427, [
       (EN.Certificate.SharedKeys.v13427, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 219), mark152, mark219, template427, [
       (EN.Certificate.SharedKeys.v13395, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 220), mark152, mark220, template427, [
       (EN.Certificate.SharedKeys.v13396, maskMove58)]⟩,
     ⟨(blockIndex 152), (blockIndex 221), mark152, mark221, template427, [
       (EN.Certificate.SharedKeys.v13428, maskMove58)]⟩,
     ⟨(blockIndex 152), (blockIndex 222), mark152, mark222, template427, [
       (EN.Certificate.SharedKeys.v13422, maskMove58)]⟩,
     ⟨(blockIndex 152), (blockIndex 223), mark152, mark223, template427, [
       (EN.Certificate.SharedKeys.v13438, maskMove58)]⟩,
     ⟨(blockIndex 152), (blockIndex 224), mark152, mark224, template427, [
       (EN.Certificate.SharedKeys.v13434, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 225), mark152, mark225, template427, [
       (EN.Certificate.SharedKeys.v13437, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 226), mark152, mark226, template428, [
       (EN.Certificate.SharedKeys.v12747, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 227), mark152, mark227, template428, [
       (EN.Certificate.SharedKeys.v12754, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 228), mark152, mark228, template428, [
       (EN.Certificate.SharedKeys.v12760, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 229), mark152, mark229, template428, [
       (EN.Certificate.SharedKeys.v12790, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 230), mark152, mark230, template428, [
       (EN.Certificate.SharedKeys.v12781, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 231), mark152, mark231, template428, [
       (EN.Certificate.SharedKeys.v12786, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 232), mark152, mark232, template428, [
       (EN.Certificate.SharedKeys.v12767, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 233), mark152, mark233, template428, [
       (EN.Certificate.SharedKeys.v12774, maskMove62)]⟩,
     ⟨(blockIndex 152), (blockIndex 234), mark152, mark234, template429, [
       (EN.Certificate.SharedKeys.v12875, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 235), mark152, mark235, template429, [
       (EN.Certificate.SharedKeys.v12882, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 236), mark152, mark236, template429, [
       (EN.Certificate.SharedKeys.v12888, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 237), mark152, mark237, template429, [
       (EN.Certificate.SharedKeys.v12837, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 238), mark152, mark238, template429, [
       (EN.Certificate.SharedKeys.v12923, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 239), mark152, mark239, template429, [
       (EN.Certificate.SharedKeys.v12909, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 240), mark152, mark240, template429, [
       (EN.Certificate.SharedKeys.v12916, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 241), mark152, mark241, template429, [
       (EN.Certificate.SharedKeys.v12895, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 242), mark152, mark242, template429, [
       (EN.Certificate.SharedKeys.v12902, maskMove66)]⟩,
     ⟨(blockIndex 152), (blockIndex 243), mark152, mark243, template430, [
       (EN.Certificate.SharedKeys.v13459, maskMove68)]⟩] (by checked_rfl)

end Representatives17984

namespace Representatives18016


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 244), mark152, mark244, template430, [
      (EN.Certificate.SharedKeys.v13466, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 245), mark152, mark245, template430, [
       (EN.Certificate.SharedKeys.v13473, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 246), mark152, mark246, template430, [
       (EN.Certificate.SharedKeys.v13506, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 247), mark152, mark247, template430, [
       (EN.Certificate.SharedKeys.v13499, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 248), mark152, mark248, template430, [
       (EN.Certificate.SharedKeys.v13480, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 249), mark152, mark249, template430, [
       (EN.Certificate.SharedKeys.v13513, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 250), mark152, mark250, template430, [
       (EN.Certificate.SharedKeys.v13485, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 251), mark152, mark251, template430, [
       (EN.Certificate.SharedKeys.v13492, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 252), mark152, mark252, template431, [
       (EN.Certificate.SharedKeys.v13662, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 253), mark152, mark253, template431, [
       (EN.Certificate.SharedKeys.v13669, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 254), mark152, mark254, template431, [
       (EN.Certificate.SharedKeys.v13676, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 255), mark152, mark255, template431, [
       (EN.Certificate.SharedKeys.v13629, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 256), mark152, mark256, template431, [
       (EN.Certificate.SharedKeys.v13709, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 257), mark152, mark257, template431, [
       (EN.Certificate.SharedKeys.v13702, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 258), mark152, mark258, template431, [
       (EN.Certificate.SharedKeys.v13683, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 259), mark152, mark259, template431, [
       (EN.Certificate.SharedKeys.v13716, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 260), mark152, mark260, template431, [
       (EN.Certificate.SharedKeys.v13688, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 261), mark152, mark261, template431, [
       (EN.Certificate.SharedKeys.v13695, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 262), mark152, mark262, template432, [
       (EN.Certificate.SharedKeys.v13520, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 263), mark152, mark263, template432, [
       (EN.Certificate.SharedKeys.v13466, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 264), mark152, mark264, template432, [
       (EN.Certificate.SharedKeys.v13527, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 265), mark152, mark265, template432, [
       (EN.Certificate.SharedKeys.v13553, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 266), mark152, mark266, template432, [
       (EN.Certificate.SharedKeys.v13560, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 267), mark152, mark267, template432, [
       (EN.Certificate.SharedKeys.v13546, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 268), mark152, mark268, template432, [
       (EN.Certificate.SharedKeys.v13485, maskMove73)]⟩,
     ⟨(blockIndex 152), (blockIndex 269), mark152, mark269, template432, [
       (EN.Certificate.SharedKeys.v13534, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 270), mark152, mark270, template432, [
       (EN.Certificate.SharedKeys.v13539, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 271), mark152, mark271, template433, [
       (EN.Certificate.SharedKeys.v13723, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 272), mark152, mark272, template433, [
       (EN.Certificate.SharedKeys.v13669, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 273), mark152, mark273, template433, [
       (EN.Certificate.SharedKeys.v13730, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 274), mark152, mark274, template433, [
       (EN.Certificate.SharedKeys.v13636, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 275), mark152, mark275, template433, [
       (EN.Certificate.SharedKeys.v13756, maskMove74)]⟩] (by checked_rfl)

end Representatives18016

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18048


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 276), mark152, mark276, template433, [
      (EN.Certificate.SharedKeys.v13763, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 277), mark152, mark277, template433, [
       (EN.Certificate.SharedKeys.v13749, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 278), mark152, mark278, template433, [
       (EN.Certificate.SharedKeys.v13688, maskMove75)]⟩,
     ⟨(blockIndex 152), (blockIndex 279), mark152, mark279, template433, [
       (EN.Certificate.SharedKeys.v13737, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 280), mark152, mark280, template433, [
       (EN.Certificate.SharedKeys.v13742, maskMove74)]⟩,
     ⟨(blockIndex 152), (blockIndex 281), mark152, mark281, template434, [
       (EN.Certificate.SharedKeys.v13966, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 282), mark152, mark282, template434, [
       (EN.Certificate.SharedKeys.v13973, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 283), mark152, mark283, template434, [
       (EN.Certificate.SharedKeys.v13979, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 284), mark152, mark284, template434, [
       (EN.Certificate.SharedKeys.v13986, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 285), mark152, mark285, template434, [
       (EN.Certificate.SharedKeys.v13993, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 286), mark152, mark286, template434, [
       (EN.Certificate.SharedKeys.v13854, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 287), mark152, mark287, template434, [
       (EN.Certificate.SharedKeys.v14000, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 288), mark152, mark288, template434, [
       (EN.Certificate.SharedKeys.v13861, maskMove77)]⟩,
     ⟨(blockIndex 152), (blockIndex 289), mark152, mark289, template434, [
       (EN.Certificate.SharedKeys.v13908, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 290), mark152, mark290, template434, [
       (EN.Certificate.SharedKeys.v13940, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 291), mark152, mark291, template435, [
       (EN.Certificate.SharedKeys.v14242, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 292), mark152, mark292, template435, [
       (EN.Certificate.SharedKeys.v14249, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 293), mark152, mark293, template435, [
       (EN.Certificate.SharedKeys.v14255, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 294), mark152, mark294, template435, [
       (EN.Certificate.SharedKeys.v14077, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 295), mark152, mark295, template435, [
       (EN.Certificate.SharedKeys.v14262, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 296), mark152, mark296, template435, [
       (EN.Certificate.SharedKeys.v14269, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 297), mark152, mark297, template435, [
       (EN.Certificate.SharedKeys.v14130, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 298), mark152, mark298, template435, [
       (EN.Certificate.SharedKeys.v14276, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 299), mark152, mark299, template435, [
       (EN.Certificate.SharedKeys.v14137, maskMove79)]⟩,
     ⟨(blockIndex 152), (blockIndex 300), mark152, mark300, template435, [
       (EN.Certificate.SharedKeys.v14184, maskMove78)]⟩,
     ⟨(blockIndex 152), (blockIndex 301), mark152, mark301, template435, [
       (EN.Certificate.SharedKeys.v14216, maskMove78)]⟩,
     ⟨(blockIndex 153), (blockIndex 153), mark153, mark153, template436, [
       (EN.Certificate.SharedKeys.v17780, maskMove624), (EN.Certificate.SharedKeys.v32038,
       maskMove1406)]⟩,
     ⟨(blockIndex 153), (blockIndex 155), mark153, mark155, template436, [
       (EN.Certificate.SharedKeys.v17782, maskMove624), (EN.Certificate.SharedKeys.v32040,
       maskMove1406)]⟩,
     ⟨(blockIndex 153), (blockIndex 156), mark153, mark156, template437, [
       (EN.Certificate.SharedKeys.v08562, maskMove38)]⟩,
     ⟨(blockIndex 153), (blockIndex 157), mark153, mark157, template436, [
       (EN.Certificate.SharedKeys.v17770, maskMove624), (EN.Certificate.SharedKeys.v32043,
       maskMove1406)]⟩,
     ⟨(blockIndex 153), (blockIndex 158), mark153, mark158, template437, [
       (EN.Certificate.SharedKeys.v08608, maskMove38)]⟩,
     ⟨(blockIndex 153), (blockIndex 159), mark153, mark159, template436, [
       (EN.Certificate.SharedKeys.v17778, maskMove624), (EN.Certificate.SharedKeys.v32033,
       maskMove1406)]⟩] (by checked_rfl)

end Representatives18048

namespace Representatives18080


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 160), mark153, mark160, template437, [
      (EN.Certificate.SharedKeys.v08629, maskMove38)]⟩,
     ⟨(blockIndex 153), (blockIndex 161), mark153, mark161, template436, [
       (EN.Certificate.SharedKeys.v17781, maskMove624), (EN.Certificate.SharedKeys.v32039,
       maskMove1406)]⟩,
     ⟨(blockIndex 153), (blockIndex 162), mark153, mark162, template437, [
       (EN.Certificate.SharedKeys.v08642, maskMove38)]⟩,
     ⟨(blockIndex 153), (blockIndex 163), mark153, mark163, template436, [
       (EN.Certificate.SharedKeys.v17783, maskMove624), (EN.Certificate.SharedKeys.v32041,
       maskMove1406)]⟩,
     ⟨(blockIndex 153), (blockIndex 164), mark153, mark164, template436, [
       (EN.Certificate.SharedKeys.v17775, maskMove625), (EN.Certificate.SharedKeys.v32042,
       maskMove1407)]⟩,
     ⟨(blockIndex 153), (blockIndex 165), mark153, mark165, template438, [
       (EN.Certificate.SharedKeys.v22696, maskMove626), (EN.Certificate.SharedKeys.v38137,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 166), mark153, mark166, template438, [
       (EN.Certificate.SharedKeys.v22697, maskMove626), (EN.Certificate.SharedKeys.v38139,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 167), mark153, mark167, template438, [
       (EN.Certificate.SharedKeys.v22681, maskMove626), (EN.Certificate.SharedKeys.v38141,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 168), mark153, mark168, template438, [
       (EN.Certificate.SharedKeys.v22698, maskMove626), (EN.Certificate.SharedKeys.v38141,
       maskMove1409)]⟩,
     ⟨(blockIndex 153), (blockIndex 169), mark153, mark169, template438, [
       (EN.Certificate.SharedKeys.v22699, maskMove626), (EN.Certificate.SharedKeys.v38132,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 170), mark153, mark170, template438, [
       (EN.Certificate.SharedKeys.v22700, maskMove626), (EN.Certificate.SharedKeys.v38138,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 171), mark153, mark171, template438, [
       (EN.Certificate.SharedKeys.v22701, maskMove626), (EN.Certificate.SharedKeys.v38140,
       maskMove1408)]⟩,
     ⟨(blockIndex 153), (blockIndex 172), mark153, mark172, template438, [
       (EN.Certificate.SharedKeys.v22687, maskMove626), (EN.Certificate.SharedKeys.v38135,
       maskMove1411)]⟩,
     ⟨(blockIndex 153), (blockIndex 173), mark153, mark173, template439, [
       (EN.Certificate.SharedKeys.v19535, maskMove630), (EN.Certificate.SharedKeys.v32174,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 174), mark153, mark174, template439, [
       (EN.Certificate.SharedKeys.v19538, maskMove630), (EN.Certificate.SharedKeys.v32176,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 175), mark153, mark175, template439, [
       (EN.Certificate.SharedKeys.v19509, maskMove630), (EN.Certificate.SharedKeys.v32180,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 176), mark153, mark176, template439, [
       (EN.Certificate.SharedKeys.v19530, maskMove630), (EN.Certificate.SharedKeys.v32157,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 177), mark153, mark177, template439, [
       (EN.Certificate.SharedKeys.v19536, maskMove630), (EN.Certificate.SharedKeys.v32175,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 178), mark153, mark178, template439, [
       (EN.Certificate.SharedKeys.v19537, maskMove630), (EN.Certificate.SharedKeys.v32166,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 179), mark153, mark179, template439, [
       (EN.Certificate.SharedKeys.v19539, maskMove630), (EN.Certificate.SharedKeys.v32177,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 180), mark153, mark180, template439, [
       (EN.Certificate.SharedKeys.v19517, maskMove630), (EN.Certificate.SharedKeys.v32178,
       maskMove1418)]⟩,
     ⟨(blockIndex 153), (blockIndex 181), mark153, mark181, template440, [
       (EN.Certificate.SharedKeys.v26752, maskMove632), (EN.Certificate.SharedKeys.v38162,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 182), mark153, mark182, template440, [
       (EN.Certificate.SharedKeys.v26755, maskMove632), (EN.Certificate.SharedKeys.v38164,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 183), mark153, mark183, template440, [
       (EN.Certificate.SharedKeys.v26722, maskMove632), (EN.Certificate.SharedKeys.v38168,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 184), mark153, mark184, template440, [
       (EN.Certificate.SharedKeys.v26757, maskMove632), (EN.Certificate.SharedKeys.v38166,
       maskMove1422)]⟩,
     ⟨(blockIndex 153), (blockIndex 185), mark153, mark185, template440, [
       (EN.Certificate.SharedKeys.v26746, maskMove632), (EN.Certificate.SharedKeys.v38148,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 186), mark153, mark186, template440, [
       (EN.Certificate.SharedKeys.v26754, maskMove632), (EN.Certificate.SharedKeys.v38163,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 187), mark153, mark187, template440, [
       (EN.Certificate.SharedKeys.v26753, maskMove632), (EN.Certificate.SharedKeys.v38158,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 188), mark153, mark188, template440, [
       (EN.Certificate.SharedKeys.v26756, maskMove632), (EN.Certificate.SharedKeys.v38165,
       maskMove1421)]⟩,
     ⟨(blockIndex 153), (blockIndex 189), mark153, mark189, template440, [
       (EN.Certificate.SharedKeys.v26731, maskMove632), (EN.Certificate.SharedKeys.v38153,
       maskMove1422)]⟩,
     ⟨(blockIndex 153), (blockIndex 190), mark153, mark190, template441, [
       (EN.Certificate.SharedKeys.v19547, maskMove639), (EN.Certificate.SharedKeys.v32189,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 191), mark153, mark191, template441, [
       (EN.Certificate.SharedKeys.v19538, maskMove639), (EN.Certificate.SharedKeys.v32176,
       maskMove1430)]⟩] (by checked_rfl)

end Representatives18080

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18112


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 192), mark153, mark192, template441, [
      (EN.Certificate.SharedKeys.v19512, maskMove639), (EN.Certificate.SharedKeys.v32193,
      maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 193), mark153, mark193, template441, [
       (EN.Certificate.SharedKeys.v19533, maskMove639), (EN.Certificate.SharedKeys.v32159,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 194), mark153, mark194, template441, [
       (EN.Certificate.SharedKeys.v19548, maskMove639), (EN.Certificate.SharedKeys.v32190,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 195), mark153, mark195, template441, [
       (EN.Certificate.SharedKeys.v19542, maskMove639), (EN.Certificate.SharedKeys.v32183,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 196), mark153, mark196, template441, [
       (EN.Certificate.SharedKeys.v19545, maskMove639), (EN.Certificate.SharedKeys.v32168,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 197), mark153, mark197, template441, [
       (EN.Certificate.SharedKeys.v19520, maskMove639), (EN.Certificate.SharedKeys.v32191,
       maskMove1430)]⟩,
     ⟨(blockIndex 153), (blockIndex 198), mark153, mark198, template442, [
       (EN.Certificate.SharedKeys.v26767, maskMove641), (EN.Certificate.SharedKeys.v38176,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 199), mark153, mark199, template442, [
       (EN.Certificate.SharedKeys.v26755, maskMove641), (EN.Certificate.SharedKeys.v38164,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 200), mark153, mark200, template442, [
       (EN.Certificate.SharedKeys.v26725, maskMove641), (EN.Certificate.SharedKeys.v38178,
       maskMove1433)]⟩,
     ⟨(blockIndex 153), (blockIndex 201), mark153, mark201, template442, [
       (EN.Certificate.SharedKeys.v26769, maskMove641), (EN.Certificate.SharedKeys.v38168,
       maskMove1433)]⟩,
     ⟨(blockIndex 153), (blockIndex 202), mark153, mark202, template442, [
       (EN.Certificate.SharedKeys.v26749, maskMove641), (EN.Certificate.SharedKeys.v38150,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 203), mark153, mark203, template442, [
       (EN.Certificate.SharedKeys.v26768, maskMove641), (EN.Certificate.SharedKeys.v38177,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 204), mark153, mark204, template442, [
       (EN.Certificate.SharedKeys.v26764, maskMove641), (EN.Certificate.SharedKeys.v38171,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 205), mark153, mark205, template442, [
       (EN.Certificate.SharedKeys.v26760, maskMove641), (EN.Certificate.SharedKeys.v38160,
       maskMove1432)]⟩,
     ⟨(blockIndex 153), (blockIndex 206), mark153, mark206, template442, [
       (EN.Certificate.SharedKeys.v26734, maskMove641), (EN.Certificate.SharedKeys.v38155,
       maskMove1433)]⟩,
     ⟨(blockIndex 153), (blockIndex 207), mark153, mark207, template443, [
       (EN.Certificate.SharedKeys.v20945, maskMove648), (EN.Certificate.SharedKeys.v33137,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 208), mark153, mark208, template443, [
       (EN.Certificate.SharedKeys.v20948, maskMove648), (EN.Certificate.SharedKeys.v33139,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 209), mark153, mark209, template443, [
       (EN.Certificate.SharedKeys.v20935, maskMove648), (EN.Certificate.SharedKeys.v33143,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 210), mark153, mark210, template443, [
       (EN.Certificate.SharedKeys.v20943, maskMove648), (EN.Certificate.SharedKeys.v33121,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 211), mark153, mark211, template443, [
       (EN.Certificate.SharedKeys.v20947, maskMove648), (EN.Certificate.SharedKeys.v33138,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 212), mark153, mark212, template443, [
       (EN.Certificate.SharedKeys.v20946, maskMove648), (EN.Certificate.SharedKeys.v33128,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 213), mark153, mark213, template443, [
       (EN.Certificate.SharedKeys.v20950, maskMove648), (EN.Certificate.SharedKeys.v33140,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 214), mark153, mark214, template443, [
       (EN.Certificate.SharedKeys.v20949, maskMove648), (EN.Certificate.SharedKeys.v33131,
       maskMove1441)]⟩,
     ⟨(blockIndex 153), (blockIndex 215), mark153, mark215, template443, [
       (EN.Certificate.SharedKeys.v20936, maskMove650), (EN.Certificate.SharedKeys.v33141,
       maskMove1440)]⟩,
     ⟨(blockIndex 153), (blockIndex 216), mark153, mark216, template444, [
       (EN.Certificate.SharedKeys.v30765, maskMove654), (EN.Certificate.SharedKeys.v38227,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 217), mark153, mark217, template444, [
       (EN.Certificate.SharedKeys.v30768, maskMove654), (EN.Certificate.SharedKeys.v38229,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 218), mark153, mark218, template444, [
       (EN.Certificate.SharedKeys.v30752, maskMove654), (EN.Certificate.SharedKeys.v38218,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 219), mark153, mark219, template444, [
       (EN.Certificate.SharedKeys.v30771, maskMove654), (EN.Certificate.SharedKeys.v38207,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 220), mark153, mark220, template444, [
       (EN.Certificate.SharedKeys.v30762, maskMove654), (EN.Certificate.SharedKeys.v38225,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 221), mark153, mark221, template444, [
       (EN.Certificate.SharedKeys.v30767, maskMove654), (EN.Certificate.SharedKeys.v38228,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 222), mark153, mark222, template444, [
       (EN.Certificate.SharedKeys.v30766, maskMove654), (EN.Certificate.SharedKeys.v38198,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 223), mark153, mark223, template444, [
       (EN.Certificate.SharedKeys.v30770, maskMove654), (EN.Certificate.SharedKeys.v38230,
       maskMove1448)]⟩] (by checked_rfl)

end Representatives18112

namespace Representatives18144


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 224), mark153, mark224, template444, [
      (EN.Certificate.SharedKeys.v30769, maskMove654), (EN.Certificate.SharedKeys.v38200,
      maskMove1449)]⟩,
     ⟨(blockIndex 153), (blockIndex 225), mark153, mark225, template444, [
       (EN.Certificate.SharedKeys.v30753, maskMove656), (EN.Certificate.SharedKeys.v38189,
       maskMove1448)]⟩,
     ⟨(blockIndex 153), (blockIndex 226), mark153, mark226, template445, [
       (EN.Certificate.SharedKeys.v22914, maskMove679), (EN.Certificate.SharedKeys.v38252,
       maskMove1475)]⟩,
     ⟨(blockIndex 153), (blockIndex 227), mark153, mark227, template445, [
       (EN.Certificate.SharedKeys.v22915, maskMove679), (EN.Certificate.SharedKeys.v38254,
       maskMove1475)]⟩,
     ⟨(blockIndex 153), (blockIndex 228), mark153, mark228, template445, [
       (EN.Certificate.SharedKeys.v22891, maskMove679), (EN.Certificate.SharedKeys.v38244,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 229), mark153, mark229, template445, [
       (EN.Certificate.SharedKeys.v22913, maskMove679), (EN.Certificate.SharedKeys.v38251,
       maskMove1475)]⟩,
     ⟨(blockIndex 153), (blockIndex 230), mark153, mark230, template445, [
       (EN.Certificate.SharedKeys.v22907, maskMove679), (EN.Certificate.SharedKeys.v38253,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 231), mark153, mark231, template445, [
       (EN.Certificate.SharedKeys.v22908, maskMove680), (EN.Certificate.SharedKeys.v38255,
       maskMove1477)]⟩,
     ⟨(blockIndex 153), (blockIndex 232), mark153, mark232, template445, [
       (EN.Certificate.SharedKeys.v22911, maskMove679), (EN.Certificate.SharedKeys.v38243,
       maskMove1475)]⟩,
     ⟨(blockIndex 153), (blockIndex 233), mark153, mark233, template445, [
       (EN.Certificate.SharedKeys.v22897, maskMove679), (EN.Certificate.SharedKeys.v38237,
       maskMove1475)]⟩,
     ⟨(blockIndex 153), (blockIndex 234), mark153, mark234, template446, [
       (EN.Certificate.SharedKeys.v30438, maskMove683), (EN.Certificate.SharedKeys.v38488,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 235), mark153, mark235, template446, [
       (EN.Certificate.SharedKeys.v30439, maskMove683), (EN.Certificate.SharedKeys.v38490,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 236), mark153, mark236, template446, [
       (EN.Certificate.SharedKeys.v30420, maskMove683), (EN.Certificate.SharedKeys.v38479,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 237), mark153, mark237, template446, [
       (EN.Certificate.SharedKeys.v30440, maskMove683), (EN.Certificate.SharedKeys.v38461,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 238), mark153, mark238, template446, [
       (EN.Certificate.SharedKeys.v30444, maskMove683), (EN.Certificate.SharedKeys.v38486,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 239), mark153, mark239, template446, [
       (EN.Certificate.SharedKeys.v30441, maskMove683), (EN.Certificate.SharedKeys.v38489,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 240), mark153, mark240, template446, [
       (EN.Certificate.SharedKeys.v30442, maskMove683), (EN.Certificate.SharedKeys.v38491,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 241), mark153, mark241, template446, [
       (EN.Certificate.SharedKeys.v30443, maskMove683), (EN.Certificate.SharedKeys.v38468,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 242), mark153, mark242, template446, [
       (EN.Certificate.SharedKeys.v30427, maskMove683), (EN.Certificate.SharedKeys.v38453,
       maskMove1483)]⟩,
     ⟨(blockIndex 153), (blockIndex 243), mark153, mark243, template447, [
       (EN.Certificate.SharedKeys.v27005, maskMove692), (EN.Certificate.SharedKeys.v38343,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 244), mark153, mark244, template447, [
       (EN.Certificate.SharedKeys.v27009, maskMove692), (EN.Certificate.SharedKeys.v38345,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 245), mark153, mark245, template447, [
       (EN.Certificate.SharedKeys.v26988, maskMove692), (EN.Certificate.SharedKeys.v38328,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 246), mark153, mark246, template447, [
       (EN.Certificate.SharedKeys.v27001, maskMove693), (EN.Certificate.SharedKeys.v38339,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 247), mark153, mark247, template447, [
       (EN.Certificate.SharedKeys.v27000, maskMove692), (EN.Certificate.SharedKeys.v38344,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 248), mark153, mark248, template447, [
       (EN.Certificate.SharedKeys.v27006, maskMove693), (EN.Certificate.SharedKeys.v38304,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 249), mark153, mark249, template447, [
       (EN.Certificate.SharedKeys.v27007, maskMove692), (EN.Certificate.SharedKeys.v38346,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 250), mark153, mark250, template447, [
       (EN.Certificate.SharedKeys.v27008, maskMove692), (EN.Certificate.SharedKeys.v38313,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 251), mark153, mark251, template447, [
       (EN.Certificate.SharedKeys.v26989, maskMove693), (EN.Certificate.SharedKeys.v38294,
       maskMove1495)]⟩,
     ⟨(blockIndex 153), (blockIndex 252), mark153, mark252, template448, [
       (EN.Certificate.SharedKeys.v36796, maskMove695), (EN.Certificate.SharedKeys.v38600,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 253), mark153, mark253, template448, [
       (EN.Certificate.SharedKeys.v36801, maskMove695), (EN.Certificate.SharedKeys.v38602,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 254), mark153, mark254, template448, [
       (EN.Certificate.SharedKeys.v36782, maskMove695), (EN.Certificate.SharedKeys.v38585,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 255), mark153, mark255, template448, [
       (EN.Certificate.SharedKeys.v36800, maskMove695), (EN.Certificate.SharedKeys.v38561,
       maskMove1499)]⟩] (by checked_rfl)

end Representatives18144

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18176


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 256), mark153, mark256, template448, [
      (EN.Certificate.SharedKeys.v36799, maskMove695), (EN.Certificate.SharedKeys.v38596,
      maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 257), mark153, mark257, template448, [
       (EN.Certificate.SharedKeys.v36797, maskMove695), (EN.Certificate.SharedKeys.v38601,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 258), mark153, mark258, template448, [
       (EN.Certificate.SharedKeys.v36798, maskMove695), (EN.Certificate.SharedKeys.v38551,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 259), mark153, mark259, template448, [
       (EN.Certificate.SharedKeys.v36803, maskMove695), (EN.Certificate.SharedKeys.v38603,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 260), mark153, mark260, template448, [
       (EN.Certificate.SharedKeys.v36802, maskMove695), (EN.Certificate.SharedKeys.v38570,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 261), mark153, mark261, template448, [
       (EN.Certificate.SharedKeys.v36784, maskMove696), (EN.Certificate.SharedKeys.v38540,
       maskMove1499)]⟩,
     ⟨(blockIndex 153), (blockIndex 262), mark153, mark262, template449, [
       (EN.Certificate.SharedKeys.v27012, maskMove729), (EN.Certificate.SharedKeys.v38350,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 263), mark153, mark263, template449, [
       (EN.Certificate.SharedKeys.v27009, maskMove728), (EN.Certificate.SharedKeys.v38345,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 264), mark153, mark264, template449, [
       (EN.Certificate.SharedKeys.v26992, maskMove728), (EN.Certificate.SharedKeys.v38330,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 265), mark153, mark265, template449, [
       (EN.Certificate.SharedKeys.v27003, maskMove729), (EN.Certificate.SharedKeys.v38341,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 266), mark153, mark266, template449, [
       (EN.Certificate.SharedKeys.v27011, maskMove729), (EN.Certificate.SharedKeys.v38351,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 267), mark153, mark267, template449, [
       (EN.Certificate.SharedKeys.v27004, maskMove728), (EN.Certificate.SharedKeys.v38348,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 268), mark153, mark268, template449, [
       (EN.Certificate.SharedKeys.v27008, maskMove729), (EN.Certificate.SharedKeys.v38306,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 269), mark153, mark269, template449, [
       (EN.Certificate.SharedKeys.v27013, maskMove729), (EN.Certificate.SharedKeys.v38315,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 270), mark153, mark270, template449, [
       (EN.Certificate.SharedKeys.v26991, maskMove729), (EN.Certificate.SharedKeys.v38296,
       maskMove1527)]⟩,
     ⟨(blockIndex 153), (blockIndex 271), mark153, mark271, template450, [
       (EN.Certificate.SharedKeys.v36813, maskMove731), (EN.Certificate.SharedKeys.v38607,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 272), mark153, mark272, template450, [
       (EN.Certificate.SharedKeys.v36801, maskMove731), (EN.Certificate.SharedKeys.v38602,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 273), mark153, mark273, template450, [
       (EN.Certificate.SharedKeys.v36787, maskMove731), (EN.Certificate.SharedKeys.v38587,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 274), mark153, mark274, template450, [
       (EN.Certificate.SharedKeys.v36811, maskMove731), (EN.Certificate.SharedKeys.v38563,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 275), mark153, mark275, template450, [
       (EN.Certificate.SharedKeys.v36808, maskMove732), (EN.Certificate.SharedKeys.v38598,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 276), mark153, mark276, template450, [
       (EN.Certificate.SharedKeys.v36815, maskMove731), (EN.Certificate.SharedKeys.v38608,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 277), mark153, mark277, template450, [
       (EN.Certificate.SharedKeys.v36807, maskMove731), (EN.Certificate.SharedKeys.v38605,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 278), mark153, mark278, template450, [
       (EN.Certificate.SharedKeys.v36802, maskMove732), (EN.Certificate.SharedKeys.v38553,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 279), mark153, mark279, template450, [
       (EN.Certificate.SharedKeys.v36814, maskMove731), (EN.Certificate.SharedKeys.v38572,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 280), mark153, mark280, template450, [
       (EN.Certificate.SharedKeys.v36788, maskMove732), (EN.Certificate.SharedKeys.v38542,
       maskMove1530)]⟩,
     ⟨(blockIndex 153), (blockIndex 281), mark153, mark281, template451, [
       (EN.Certificate.SharedKeys.v31013, maskMove740), (EN.Certificate.SharedKeys.v38440,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 282), mark153, mark282, template451, [
       (EN.Certificate.SharedKeys.v31014, maskMove740), (EN.Certificate.SharedKeys.v38442,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 283), mark153, mark283, template451, [
       (EN.Certificate.SharedKeys.v30988, maskMove740), (EN.Certificate.SharedKeys.v38431,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 284), mark153, mark284, template451, [
       (EN.Certificate.SharedKeys.v30999, maskMove740), (EN.Certificate.SharedKeys.v38438,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 285), mark153, mark285, template451, [
       (EN.Certificate.SharedKeys.v31009, maskMove740), (EN.Certificate.SharedKeys.v38441,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 286), mark153, mark286, template451, [
       (EN.Certificate.SharedKeys.v31003, maskMove740), (EN.Certificate.SharedKeys.v38411,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 287), mark153, mark287, template451, [
       (EN.Certificate.SharedKeys.v31011, maskMove741), (EN.Certificate.SharedKeys.v38443,
       maskMove1538)]⟩] (by checked_rfl)

end Representatives18176

namespace Representatives18208


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 288), mark153, mark288, template451, [
      (EN.Certificate.SharedKeys.v31006, maskMove741), (EN.Certificate.SharedKeys.v38413,
      maskMove1539)]⟩,
     ⟨(blockIndex 153), (blockIndex 289), mark153, mark289, template451, [
       (EN.Certificate.SharedKeys.v31015, maskMove740), (EN.Certificate.SharedKeys.v38420,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 290), mark153, mark290, template451, [
       (EN.Certificate.SharedKeys.v30981, maskMove740), (EN.Certificate.SharedKeys.v38402,
       maskMove1538)]⟩,
     ⟨(blockIndex 153), (blockIndex 291), mark153, mark291, template452, [
       (EN.Certificate.SharedKeys.v37918, maskMove744), (EN.Certificate.SharedKeys.v38716,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 292), mark153, mark292, template452, [
       (EN.Certificate.SharedKeys.v37920, maskMove744), (EN.Certificate.SharedKeys.v38718,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 293), mark153, mark293, template452, [
       (EN.Certificate.SharedKeys.v37888, maskMove744), (EN.Certificate.SharedKeys.v38707,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 294), mark153, mark294, template452, [
       (EN.Certificate.SharedKeys.v37909, maskMove744), (EN.Certificate.SharedKeys.v38689,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 295), mark153, mark295, template452, [
       (EN.Certificate.SharedKeys.v37916, maskMove744), (EN.Certificate.SharedKeys.v38714,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 296), mark153, mark296, template452, [
       (EN.Certificate.SharedKeys.v37919, maskMove744), (EN.Certificate.SharedKeys.v38717,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 297), mark153, mark297, template452, [
       (EN.Certificate.SharedKeys.v37902, maskMove744), (EN.Certificate.SharedKeys.v38679,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 298), mark153, mark298, template452, [
       (EN.Certificate.SharedKeys.v37921, maskMove744), (EN.Certificate.SharedKeys.v38719,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 299), mark153, mark299, template452, [
       (EN.Certificate.SharedKeys.v37904, maskMove745), (EN.Certificate.SharedKeys.v38681,
       maskMove1544)]⟩,
     ⟨(blockIndex 153), (blockIndex 300), mark153, mark300, template452, [
       (EN.Certificate.SharedKeys.v37913, maskMove744), (EN.Certificate.SharedKeys.v38696,
       maskMove1543)]⟩,
     ⟨(blockIndex 153), (blockIndex 301), mark153, mark301, template452, [
       (EN.Certificate.SharedKeys.v37880, maskMove744), (EN.Certificate.SharedKeys.v38669,
       maskMove1543)]⟩,
     ⟨(blockIndex 156), (blockIndex 156), mark156, mark156, template419, [
       (EN.Certificate.SharedKeys.v02151, maskMove0)]⟩,
     ⟨(blockIndex 156), (blockIndex 157), mark156, mark157, template420, [
       (EN.Certificate.SharedKeys.v08543, maskMove38)]⟩,
     ⟨(blockIndex 156), (blockIndex 158), mark156, mark158, template419, [
       (EN.Certificate.SharedKeys.v02167, maskMove0)]⟩,
     ⟨(blockIndex 156), (blockIndex 159), mark156, mark159, template420, [
       (EN.Certificate.SharedKeys.v08555, maskMove38)]⟩,
     ⟨(blockIndex 156), (blockIndex 160), mark156, mark160, template419, [
       (EN.Certificate.SharedKeys.v02183, maskMove0)]⟩,
     ⟨(blockIndex 156), (blockIndex 161), mark156, mark161, template420, [
       (EN.Certificate.SharedKeys.v08569, maskMove38)]⟩,
     ⟨(blockIndex 156), (blockIndex 164), mark156, mark164, template420, [
       (EN.Certificate.SharedKeys.v08549, maskMove38)]⟩,
     ⟨(blockIndex 156), (blockIndex 165), mark156, mark165, template421, [
       (EN.Certificate.SharedKeys.v12346, maskMove40)]⟩,
     ⟨(blockIndex 156), (blockIndex 167), mark156, mark167, template421, [
       (EN.Certificate.SharedKeys.v12339, maskMove40)]⟩,
     ⟨(blockIndex 156), (blockIndex 168), mark156, mark168, template421, [
       (EN.Certificate.SharedKeys.v12349, maskMove41)]⟩,
     ⟨(blockIndex 156), (blockIndex 169), mark156, mark169, template421, [
       (EN.Certificate.SharedKeys.v12363, maskMove40)]⟩,
     ⟨(blockIndex 156), (blockIndex 170), mark156, mark170, template421, [
       (EN.Certificate.SharedKeys.v12370, maskMove40)]⟩,
     ⟨(blockIndex 156), (blockIndex 172), mark156, mark172, template421, [
       (EN.Certificate.SharedKeys.v12357, maskMove40)]⟩,
     ⟨(blockIndex 156), (blockIndex 173), mark156, mark173, template422, [
       (EN.Certificate.SharedKeys.v09894, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 174), mark156, mark174, template422, [
       (EN.Certificate.SharedKeys.v09999, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 175), mark156, mark175, template422, [
       (EN.Certificate.SharedKeys.v10034, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 176), mark156, mark176, template422, [
       (EN.Certificate.SharedKeys.v09845, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 177), mark156, mark177, template422, [
       (EN.Certificate.SharedKeys.v09971, maskMove44)]⟩] (by checked_rfl)

end Representatives18208

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18240


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 156), (blockIndex 178), mark156, mark178, template422, [
      (EN.Certificate.SharedKeys.v09936, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 179), mark156, mark179, template422, [
       (EN.Certificate.SharedKeys.v10020, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 180), mark156, mark180, template422, [
       (EN.Certificate.SharedKeys.v10041, maskMove44)]⟩,
     ⟨(blockIndex 156), (blockIndex 181), mark156, mark181, template423, [
       (EN.Certificate.SharedKeys.v12658, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 182), mark156, mark182, template423, [
       (EN.Certificate.SharedKeys.v12679, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 183), mark156, mark183, template423, [
       (EN.Certificate.SharedKeys.v12711, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 184), mark156, mark184, template423, [
       (EN.Certificate.SharedKeys.v12608, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 185), mark156, mark185, template423, [
       (EN.Certificate.SharedKeys.v12634, maskMove46)]⟩,
     ⟨(blockIndex 156), (blockIndex 186), mark156, mark186, template423, [
       (EN.Certificate.SharedKeys.v12725, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 187), mark156, mark187, template423, [
       (EN.Certificate.SharedKeys.v12698, maskMove46)]⟩,
     ⟨(blockIndex 156), (blockIndex 188), mark156, mark188, template423, [
       (EN.Certificate.SharedKeys.v12729, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 189), mark156, mark189, template423, [
       (EN.Certificate.SharedKeys.v12718, maskMove45)]⟩,
     ⟨(blockIndex 156), (blockIndex 207), mark156, mark207, template426, [
       (EN.Certificate.SharedKeys.v11037, maskMove50)]⟩,
     ⟨(blockIndex 156), (blockIndex 209), mark156, mark209, template426, [
       (EN.Certificate.SharedKeys.v11069, maskMove50)]⟩,
     ⟨(blockIndex 156), (blockIndex 210), mark156, mark210, template426, [
       (EN.Certificate.SharedKeys.v10993, maskMove50)]⟩,
     ⟨(blockIndex 156), (blockIndex 211), mark156, mark211, template426, [
       (EN.Certificate.SharedKeys.v11062, maskMove50)]⟩,
     ⟨(blockIndex 156), (blockIndex 212), mark156, mark212, template426, [
       (EN.Certificate.SharedKeys.v11044, maskMove52)]⟩,
     ⟨(blockIndex 156), (blockIndex 215), mark156, mark215, template426, [
       (EN.Certificate.SharedKeys.v11074, maskMove50)]⟩,
     ⟨(blockIndex 156), (blockIndex 216), mark156, mark216, template427, [
       (EN.Certificate.SharedKeys.v13427, maskMove54)]⟩,
     ⟨(blockIndex 156), (blockIndex 218), mark156, mark218, template427, [
       (EN.Certificate.SharedKeys.v13444, maskMove54)]⟩,
     ⟨(blockIndex 156), (blockIndex 219), mark156, mark219, template427, [
       (EN.Certificate.SharedKeys.v13402, maskMove54)]⟩,
     ⟨(blockIndex 156), (blockIndex 220), mark156, mark220, template427, [
       (EN.Certificate.SharedKeys.v13412, maskMove58)]⟩,
     ⟨(blockIndex 156), (blockIndex 221), mark156, mark221, template427, [
       (EN.Certificate.SharedKeys.v13455, maskMove54)]⟩,
     ⟨(blockIndex 156), (blockIndex 222), mark156, mark222, template427, [
       (EN.Certificate.SharedKeys.v13437, maskMove56)]⟩,
     ⟨(blockIndex 156), (blockIndex 225), mark156, mark225, template427, [
       (EN.Certificate.SharedKeys.v13450, maskMove54)]⟩,
     ⟨(blockIndex 156), (blockIndex 226), mark156, mark226, template428, [
       (EN.Certificate.SharedKeys.v12760, maskMove62)]⟩,
     ⟨(blockIndex 156), (blockIndex 228), mark156, mark228, template428, [
       (EN.Certificate.SharedKeys.v12797, maskMove62)]⟩,
     ⟨(blockIndex 156), (blockIndex 229), mark156, mark229, template428, [
       (EN.Certificate.SharedKeys.v12813, maskMove62)]⟩,
     ⟨(blockIndex 156), (blockIndex 230), mark156, mark230, template428, [
       (EN.Certificate.SharedKeys.v12771, maskMove64)]⟩,
     ⟨(blockIndex 156), (blockIndex 232), mark156, mark232, template428, [
       (EN.Certificate.SharedKeys.v12803, maskMove62)]⟩,
     ⟨(blockIndex 156), (blockIndex 233), mark156, mark233, template428, [
       (EN.Certificate.SharedKeys.v12807, maskMove62)]⟩,
     ⟨(blockIndex 156), (blockIndex 234), mark156, mark234, template429, [
       (EN.Certificate.SharedKeys.v12888, maskMove66)]⟩] (by checked_rfl)

end Representatives18240

namespace Representatives18272


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 156), (blockIndex 236), mark156, mark236, template429, [
      (EN.Certificate.SharedKeys.v12930, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 237), mark156, mark237, template429, [
       (EN.Certificate.SharedKeys.v12844, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 238), mark156, mark238, template429, [
       (EN.Certificate.SharedKeys.v12955, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 239), mark156, mark239, template429, [
       (EN.Certificate.SharedKeys.v12948, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 241), mark156, mark241, template429, [
       (EN.Certificate.SharedKeys.v12936, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 242), mark156, mark242, template429, [
       (EN.Certificate.SharedKeys.v12942, maskMove66)]⟩,
     ⟨(blockIndex 156), (blockIndex 243), mark156, mark243, template430, [
       (EN.Certificate.SharedKeys.v13473, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 244), mark156, mark244, template430, [
       (EN.Certificate.SharedKeys.v13527, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 245), mark156, mark245, template430, [
       (EN.Certificate.SharedKeys.v13567, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 246), mark156, mark246, template430, [
       (EN.Certificate.SharedKeys.v13586, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 247), mark156, mark247, template430, [
       (EN.Certificate.SharedKeys.v13579, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 248), mark156, mark248, template430, [
       (EN.Certificate.SharedKeys.v13492, maskMove69)]⟩,
     ⟨(blockIndex 156), (blockIndex 249), mark156, mark249, template430, [
       (EN.Certificate.SharedKeys.v13593, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 250), mark156, mark250, template430, [
       (EN.Certificate.SharedKeys.v13539, maskMove69)]⟩,
     ⟨(blockIndex 156), (blockIndex 251), mark156, mark251, template430, [
       (EN.Certificate.SharedKeys.v13574, maskMove68)]⟩,
     ⟨(blockIndex 156), (blockIndex 252), mark156, mark252, template431, [
       (EN.Certificate.SharedKeys.v13676, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 253), mark156, mark253, template431, [
       (EN.Certificate.SharedKeys.v13730, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 254), mark156, mark254, template431, [
       (EN.Certificate.SharedKeys.v13770, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 255), mark156, mark255, template431, [
       (EN.Certificate.SharedKeys.v13643, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 256), mark156, mark256, template431, [
       (EN.Certificate.SharedKeys.v13789, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 257), mark156, mark257, template431, [
       (EN.Certificate.SharedKeys.v13782, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 258), mark156, mark258, template431, [
       (EN.Certificate.SharedKeys.v13695, maskMove71)]⟩,
     ⟨(blockIndex 156), (blockIndex 259), mark156, mark259, template431, [
       (EN.Certificate.SharedKeys.v13796, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 260), mark156, mark260, template431, [
       (EN.Certificate.SharedKeys.v13742, maskMove71)]⟩,
     ⟨(blockIndex 156), (blockIndex 261), mark156, mark261, template431, [
       (EN.Certificate.SharedKeys.v13777, maskMove70)]⟩,
     ⟨(blockIndex 156), (blockIndex 281), mark156, mark281, template434, [
       (EN.Certificate.SharedKeys.v13979, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 283), mark156, mark283, template434, [
       (EN.Certificate.SharedKeys.v14007, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 284), mark156, mark284, template434, [
       (EN.Certificate.SharedKeys.v14013, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 285), mark156, mark285, template434, [
       (EN.Certificate.SharedKeys.v14019, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 286), mark156, mark286, template434, [
       (EN.Certificate.SharedKeys.v13868, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 289), mark156, mark289, template434, [
       (EN.Certificate.SharedKeys.v13915, maskMove76)]⟩,
     ⟨(blockIndex 156), (blockIndex 290), mark156, mark290, template434, [
       (EN.Certificate.SharedKeys.v13947, maskMove76)]⟩] (by checked_rfl)

end Representatives18272

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18304


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 156), (blockIndex 291), mark156, mark291, template435, [
      (EN.Certificate.SharedKeys.v14255, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 293), mark156, mark293, template435, [
       (EN.Certificate.SharedKeys.v14283, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 294), mark156, mark294, template435, [
       (EN.Certificate.SharedKeys.v14084, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 295), mark156, mark295, template435, [
       (EN.Certificate.SharedKeys.v14289, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 296), mark156, mark296, template435, [
       (EN.Certificate.SharedKeys.v14295, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 297), mark156, mark297, template435, [
       (EN.Certificate.SharedKeys.v14144, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 300), mark156, mark300, template435, [
       (EN.Certificate.SharedKeys.v14191, maskMove78)]⟩,
     ⟨(blockIndex 156), (blockIndex 301), mark156, mark301, template435, [
       (EN.Certificate.SharedKeys.v14223, maskMove78)]⟩,
     ⟨(blockIndex 157), (blockIndex 157), mark157, mark157, template436, [
       (EN.Certificate.SharedKeys.v17767, maskMove624), (EN.Certificate.SharedKeys.v32054,
       maskMove1406)]⟩,
     ⟨(blockIndex 157), (blockIndex 158), mark157, mark158, template437, [
       (EN.Certificate.SharedKeys.v08555, maskMove38)]⟩,
     ⟨(blockIndex 157), (blockIndex 159), mark157, mark159, template436, [
       (EN.Certificate.SharedKeys.v17769, maskMove624), (EN.Certificate.SharedKeys.v32036,
       maskMove1406)]⟩,
     ⟨(blockIndex 157), (blockIndex 160), mark157, mark160, template437, [
       (EN.Certificate.SharedKeys.v08569, maskMove38)]⟩,
     ⟨(blockIndex 157), (blockIndex 161), mark157, mark161, template436, [
       (EN.Certificate.SharedKeys.v17771, maskMove624), (EN.Certificate.SharedKeys.v32048,
       maskMove1406)]⟩,
     ⟨(blockIndex 157), (blockIndex 164), mark157, mark164, template436, [
       (EN.Certificate.SharedKeys.v17768, maskMove625), (EN.Certificate.SharedKeys.v32052,
       maskMove1407)]⟩,
     ⟨(blockIndex 157), (blockIndex 165), mark157, mark165, template438, [
       (EN.Certificate.SharedKeys.v22681, maskMove626), (EN.Certificate.SharedKeys.v38141,
       maskMove1408)]⟩,
     ⟨(blockIndex 157), (blockIndex 167), mark157, mark167, template438, [
       (EN.Certificate.SharedKeys.v22678, maskMove626), (EN.Certificate.SharedKeys.v38137,
       maskMove1411)]⟩,
     ⟨(blockIndex 157), (blockIndex 168), mark157, mark168, template438, [
       (EN.Certificate.SharedKeys.v22682, maskMove626), (EN.Certificate.SharedKeys.v38139,
       maskMove1411)]⟩,
     ⟨(blockIndex 157), (blockIndex 169), mark157, mark169, template438, [
       (EN.Certificate.SharedKeys.v22683, maskMove626), (EN.Certificate.SharedKeys.v38135,
       maskMove1408)]⟩,
     ⟨(blockIndex 157), (blockIndex 170), mark157, mark170, template438, [
       (EN.Certificate.SharedKeys.v22684, maskMove626), (EN.Certificate.SharedKeys.v38142,
       maskMove1411)]⟩,
     ⟨(blockIndex 157), (blockIndex 172), mark157, mark172, template438, [
       (EN.Certificate.SharedKeys.v22679, maskMove626), (EN.Certificate.SharedKeys.v38132,
       maskMove1411)]⟩,
     ⟨(blockIndex 157), (blockIndex 173), mark157, mark173, template439, [
       (EN.Certificate.SharedKeys.v19509, maskMove630), (EN.Certificate.SharedKeys.v32180,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 174), mark157, mark174, template439, [
       (EN.Certificate.SharedKeys.v19512, maskMove630), (EN.Certificate.SharedKeys.v32193,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 175), mark157, mark175, template439, [
       (EN.Certificate.SharedKeys.v19505, maskMove630), (EN.Certificate.SharedKeys.v32207,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 176), mark157, mark176, template439, [
       (EN.Certificate.SharedKeys.v19508, maskMove630), (EN.Certificate.SharedKeys.v32163,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 177), mark157, mark177, template439, [
       (EN.Certificate.SharedKeys.v19510, maskMove630), (EN.Certificate.SharedKeys.v32187,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 178), mark157, mark178, template439, [
       (EN.Certificate.SharedKeys.v19511, maskMove630), (EN.Certificate.SharedKeys.v32172,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 179), mark157, mark179, template439, [
       (EN.Certificate.SharedKeys.v19513, maskMove630), (EN.Certificate.SharedKeys.v32198,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 180), mark157, mark180, template439, [
       (EN.Certificate.SharedKeys.v19506, maskMove630), (EN.Certificate.SharedKeys.v32202,
       maskMove1418)]⟩,
     ⟨(blockIndex 157), (blockIndex 181), mark157, mark181, template440, [
       (EN.Certificate.SharedKeys.v26722, maskMove632), (EN.Certificate.SharedKeys.v38168,
       maskMove1421)]⟩,
     ⟨(blockIndex 157), (blockIndex 182), mark157, mark182, template440, [
       (EN.Certificate.SharedKeys.v26725, maskMove632), (EN.Certificate.SharedKeys.v38178,
       maskMove1422)]⟩,
     ⟨(blockIndex 157), (blockIndex 183), mark157, mark183, template440, [
       (EN.Certificate.SharedKeys.v26718, maskMove632), (EN.Certificate.SharedKeys.v38176,
       maskMove1422)]⟩,
     ⟨(blockIndex 157), (blockIndex 184), mark157, mark184, template440, [
       (EN.Certificate.SharedKeys.v26727, maskMove632), (EN.Certificate.SharedKeys.v38164,
       maskMove1422)]⟩] (by checked_rfl)

end Representatives18304

namespace Representatives18336


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 185), mark157, mark185, template440, [
      (EN.Certificate.SharedKeys.v26721, maskMove632), (EN.Certificate.SharedKeys.v38155,
      maskMove1421)]⟩,
     ⟨(blockIndex 157), (blockIndex 186), mark157, mark186, template440, [
       (EN.Certificate.SharedKeys.v26724, maskMove632), (EN.Certificate.SharedKeys.v38174,
       maskMove1421)]⟩,
     ⟨(blockIndex 157), (blockIndex 187), mark157, mark187, template440, [
       (EN.Certificate.SharedKeys.v26723, maskMove632), (EN.Certificate.SharedKeys.v38160,
       maskMove1422)]⟩,
     ⟨(blockIndex 157), (blockIndex 188), mark157, mark188, template440, [
       (EN.Certificate.SharedKeys.v26726, maskMove632), (EN.Certificate.SharedKeys.v38179,
       maskMove1422)]⟩,
     ⟨(blockIndex 157), (blockIndex 189), mark157, mark189, template440, [
       (EN.Certificate.SharedKeys.v26719, maskMove632), (EN.Certificate.SharedKeys.v38150,
       maskMove1422)]⟩,
     ⟨(blockIndex 157), (blockIndex 207), mark157, mark207, template443, [
       (EN.Certificate.SharedKeys.v20935, maskMove648), (EN.Certificate.SharedKeys.v33143,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 209), mark157, mark209, template443, [
       (EN.Certificate.SharedKeys.v20931, maskMove648), (EN.Certificate.SharedKeys.v33158,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 210), mark157, mark210, template443, [
       (EN.Certificate.SharedKeys.v20934, maskMove648), (EN.Certificate.SharedKeys.v33125,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 211), mark157, mark211, template443, [
       (EN.Certificate.SharedKeys.v20937, maskMove648), (EN.Certificate.SharedKeys.v33149,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 212), mark157, mark212, template443, [
       (EN.Certificate.SharedKeys.v20936, maskMove648), (EN.Certificate.SharedKeys.v33135,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 215), mark157, mark215, template443, [
       (EN.Certificate.SharedKeys.v20932, maskMove648), (EN.Certificate.SharedKeys.v33153,
       maskMove1440)]⟩,
     ⟨(blockIndex 157), (blockIndex 216), mark157, mark216, template444, [
       (EN.Certificate.SharedKeys.v30752, maskMove654), (EN.Certificate.SharedKeys.v38218,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 218), mark157, mark218, template444, [
       (EN.Certificate.SharedKeys.v30748, maskMove654), (EN.Certificate.SharedKeys.v38215,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 219), mark157, mark219, template444, [
       (EN.Certificate.SharedKeys.v30755, maskMove654), (EN.Certificate.SharedKeys.v38204,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 220), mark157, mark220, template444, [
       (EN.Certificate.SharedKeys.v30751, maskMove654), (EN.Certificate.SharedKeys.v38217,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 221), mark157, mark221, template444, [
       (EN.Certificate.SharedKeys.v30754, maskMove654), (EN.Certificate.SharedKeys.v38219,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 222), mark157, mark222, template444, [
       (EN.Certificate.SharedKeys.v30753, maskMove654), (EN.Certificate.SharedKeys.v38195,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 225), mark157, mark225, template444, [
       (EN.Certificate.SharedKeys.v30749, maskMove654), (EN.Certificate.SharedKeys.v38186,
       maskMove1448)]⟩,
     ⟨(blockIndex 157), (blockIndex 226), mark157, mark226, template445, [
       (EN.Certificate.SharedKeys.v22891, maskMove679), (EN.Certificate.SharedKeys.v38244,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 228), mark157, mark228, template445, [
       (EN.Certificate.SharedKeys.v22885, maskMove679), (EN.Certificate.SharedKeys.v38238,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 229), mark157, mark229, template445, [
       (EN.Certificate.SharedKeys.v22890, maskMove679), (EN.Certificate.SharedKeys.v38242,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 230), mark157, mark230, template445, [
       (EN.Certificate.SharedKeys.v22888, maskMove679), (EN.Certificate.SharedKeys.v38243,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 232), mark157, mark232, template445, [
       (EN.Certificate.SharedKeys.v22889, maskMove679), (EN.Certificate.SharedKeys.v38240,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 233), mark157, mark233, template445, [
       (EN.Certificate.SharedKeys.v22886, maskMove679), (EN.Certificate.SharedKeys.v38234,
       maskMove1476)]⟩,
     ⟨(blockIndex 157), (blockIndex 234), mark157, mark234, template446, [
       (EN.Certificate.SharedKeys.v30420, maskMove683), (EN.Certificate.SharedKeys.v38479,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 236), mark157, mark236, template446, [
       (EN.Certificate.SharedKeys.v30417, maskMove683), (EN.Certificate.SharedKeys.v38476,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 237), mark157, mark237, template446, [
       (EN.Certificate.SharedKeys.v30421, maskMove683), (EN.Certificate.SharedKeys.v38458,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 238), mark157, mark238, template446, [
       (EN.Certificate.SharedKeys.v30424, maskMove683), (EN.Certificate.SharedKeys.v38478,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 239), mark157, mark239, template446, [
       (EN.Certificate.SharedKeys.v30422, maskMove683), (EN.Certificate.SharedKeys.v38480,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 241), mark157, mark241, template446, [
       (EN.Certificate.SharedKeys.v30423, maskMove683), (EN.Certificate.SharedKeys.v38465,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 242), mark157, mark242, template446, [
       (EN.Certificate.SharedKeys.v30418, maskMove683), (EN.Certificate.SharedKeys.v38450,
       maskMove1483)]⟩,
     ⟨(blockIndex 157), (blockIndex 243), mark157, mark243, template447, [
       (EN.Certificate.SharedKeys.v26988, maskMove692), (EN.Certificate.SharedKeys.v38328,
       maskMove1495)]⟩] (by checked_rfl)

end Representatives18336

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18368


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 244), mark157, mark244, template447, [
      (EN.Certificate.SharedKeys.v26992, maskMove692), (EN.Certificate.SharedKeys.v38330,
      maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 245), mark157, mark245, template447, [
       (EN.Certificate.SharedKeys.v26983, maskMove692), (EN.Certificate.SharedKeys.v38325,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 246), mark157, mark246, template447, [
       (EN.Certificate.SharedKeys.v26987, maskMove692), (EN.Certificate.SharedKeys.v38327,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 247), mark157, mark247, template447, [
       (EN.Certificate.SharedKeys.v26986, maskMove692), (EN.Certificate.SharedKeys.v38329,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 248), mark157, mark248, template447, [
       (EN.Certificate.SharedKeys.v26989, maskMove692), (EN.Certificate.SharedKeys.v38301,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 249), mark157, mark249, template447, [
       (EN.Certificate.SharedKeys.v26990, maskMove692), (EN.Certificate.SharedKeys.v38331,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 250), mark157, mark250, template447, [
       (EN.Certificate.SharedKeys.v26991, maskMove692), (EN.Certificate.SharedKeys.v38310,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 251), mark157, mark251, template447, [
       (EN.Certificate.SharedKeys.v26984, maskMove693), (EN.Certificate.SharedKeys.v38291,
       maskMove1495)]⟩,
     ⟨(blockIndex 157), (blockIndex 252), mark157, mark252, template448, [
       (EN.Certificate.SharedKeys.v36782, maskMove695), (EN.Certificate.SharedKeys.v38585,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 253), mark157, mark253, template448, [
       (EN.Certificate.SharedKeys.v36787, maskMove695), (EN.Certificate.SharedKeys.v38587,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 254), mark157, mark254, template448, [
       (EN.Certificate.SharedKeys.v36779, maskMove695), (EN.Certificate.SharedKeys.v38582,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 255), mark157, mark255, template448, [
       (EN.Certificate.SharedKeys.v36786, maskMove695), (EN.Certificate.SharedKeys.v38558,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 256), mark157, mark256, template448, [
       (EN.Certificate.SharedKeys.v36785, maskMove695), (EN.Certificate.SharedKeys.v38584,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 257), mark157, mark257, template448, [
       (EN.Certificate.SharedKeys.v36783, maskMove695), (EN.Certificate.SharedKeys.v38586,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 258), mark157, mark258, template448, [
       (EN.Certificate.SharedKeys.v36784, maskMove695), (EN.Certificate.SharedKeys.v38548,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 259), mark157, mark259, template448, [
       (EN.Certificate.SharedKeys.v36789, maskMove695), (EN.Certificate.SharedKeys.v38588,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 260), mark157, mark260, template448, [
       (EN.Certificate.SharedKeys.v36788, maskMove695), (EN.Certificate.SharedKeys.v38567,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 261), mark157, mark261, template448, [
       (EN.Certificate.SharedKeys.v36780, maskMove695), (EN.Certificate.SharedKeys.v38537,
       maskMove1499)]⟩,
     ⟨(blockIndex 157), (blockIndex 281), mark157, mark281, template451, [
       (EN.Certificate.SharedKeys.v30988, maskMove740), (EN.Certificate.SharedKeys.v38431,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 283), mark157, mark283, template451, [
       (EN.Certificate.SharedKeys.v30983, maskMove740), (EN.Certificate.SharedKeys.v38428,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 284), mark157, mark284, template451, [
       (EN.Certificate.SharedKeys.v30985, maskMove740), (EN.Certificate.SharedKeys.v38430,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 285), mark157, mark285, template451, [
       (EN.Certificate.SharedKeys.v30987, maskMove740), (EN.Certificate.SharedKeys.v38432,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 286), mark157, mark286, template451, [
       (EN.Certificate.SharedKeys.v30986, maskMove740), (EN.Certificate.SharedKeys.v38408,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 289), mark157, mark289, template451, [
       (EN.Certificate.SharedKeys.v30989, maskMove740), (EN.Certificate.SharedKeys.v38417,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 290), mark157, mark290, template451, [
       (EN.Certificate.SharedKeys.v30976, maskMove740), (EN.Certificate.SharedKeys.v38399,
       maskMove1538)]⟩,
     ⟨(blockIndex 157), (blockIndex 291), mark157, mark291, template452, [
       (EN.Certificate.SharedKeys.v37888, maskMove744), (EN.Certificate.SharedKeys.v38707,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 293), mark157, mark293, template452, [
       (EN.Certificate.SharedKeys.v37882, maskMove744), (EN.Certificate.SharedKeys.v38704,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 294), mark157, mark294, template452, [
       (EN.Certificate.SharedKeys.v37885, maskMove744), (EN.Certificate.SharedKeys.v38686,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 295), mark157, mark295, template452, [
       (EN.Certificate.SharedKeys.v37887, maskMove744), (EN.Certificate.SharedKeys.v38706,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 296), mark157, mark296, template452, [
       (EN.Certificate.SharedKeys.v37889, maskMove744), (EN.Certificate.SharedKeys.v38708,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 297), mark157, mark297, template452, [
       (EN.Certificate.SharedKeys.v37884, maskMove744), (EN.Certificate.SharedKeys.v38676,
       maskMove1543)]⟩,
     ⟨(blockIndex 157), (blockIndex 300), mark157, mark300, template452, [
       (EN.Certificate.SharedKeys.v37886, maskMove744), (EN.Certificate.SharedKeys.v38693,
       maskMove1543)]⟩] (by checked_rfl)

end Representatives18368

namespace Representatives18400


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 301), mark157, mark301, template452, [
      (EN.Certificate.SharedKeys.v37874, maskMove744), (EN.Certificate.SharedKeys.v38666,
      maskMove1543)]⟩,
     ⟨(blockIndex 158), (blockIndex 158), mark158, mark158, template419, [
       (EN.Certificate.SharedKeys.v02204, maskMove0)]⟩,
     ⟨(blockIndex 158), (blockIndex 159), mark158, mark159, template420, [
       (EN.Certificate.SharedKeys.v08601, maskMove38)]⟩,
     ⟨(blockIndex 158), (blockIndex 160), mark158, mark160, template419, [
       (EN.Certificate.SharedKeys.v02220, maskMove0)]⟩,
     ⟨(blockIndex 158), (blockIndex 161), mark158, mark161, template420, [
       (EN.Certificate.SharedKeys.v08615, maskMove38)]⟩,
     ⟨(blockIndex 158), (blockIndex 164), mark158, mark164, template420, [
       (EN.Certificate.SharedKeys.v08581, maskMove38)]⟩,
     ⟨(blockIndex 158), (blockIndex 165), mark158, mark165, template421, [
       (EN.Certificate.SharedKeys.v12390, maskMove41)]⟩,
     ⟨(blockIndex 158), (blockIndex 167), mark158, mark167, template421, [
       (EN.Certificate.SharedKeys.v12363, maskMove40)]⟩,
     ⟨(blockIndex 158), (blockIndex 168), mark158, mark168, template421, [
       (EN.Certificate.SharedKeys.v12360, maskMove41)]⟩,
     ⟨(blockIndex 158), (blockIndex 169), mark158, mark169, template421, [
       (EN.Certificate.SharedKeys.v12424, maskMove41)]⟩,
     ⟨(blockIndex 158), (blockIndex 170), mark158, mark170, template421, [
       (EN.Certificate.SharedKeys.v12429, maskMove41)]⟩,
     ⟨(blockIndex 158), (blockIndex 172), mark158, mark172, template421, [
       (EN.Certificate.SharedKeys.v12413, maskMove41)]⟩,
     ⟨(blockIndex 158), (blockIndex 173), mark158, mark173, template422, [
       (EN.Certificate.SharedKeys.v09810, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 174), mark158, mark174, template422, [
       (EN.Certificate.SharedKeys.v09831, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 175), mark158, mark175, template422, [
       (EN.Certificate.SharedKeys.v09845, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 176), mark158, mark176, template422, [
       (EN.Certificate.SharedKeys.v09803, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 177), mark158, mark177, template422, [
       (EN.Certificate.SharedKeys.v09824, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 178), mark158, mark178, template422, [
       (EN.Certificate.SharedKeys.v09817, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 179), mark158, mark179, template422, [
       (EN.Certificate.SharedKeys.v09838, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 180), mark158, mark180, template422, [
       (EN.Certificate.SharedKeys.v09852, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 181), mark158, mark181, template423, [
       (EN.Certificate.SharedKeys.v12595, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 182), mark158, mark182, template423, [
       (EN.Certificate.SharedKeys.v12616, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 183), mark158, mark183, template423, [
       (EN.Certificate.SharedKeys.v12634, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 184), mark158, mark184, template423, [
       (EN.Certificate.SharedKeys.v12629, maskMove45)]⟩,
     ⟨(blockIndex 158), (blockIndex 185), mark158, mark185, template423, [
       (EN.Certificate.SharedKeys.v12588, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 186), mark158, mark186, template423, [
       (EN.Certificate.SharedKeys.v12609, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 187), mark158, mark187, template423, [
       (EN.Certificate.SharedKeys.v12602, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 188), mark158, mark188, template423, [
       (EN.Certificate.SharedKeys.v12623, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 189), mark158, mark189, template423, [
       (EN.Certificate.SharedKeys.v12641, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 207), mark158, mark207, template426, [
       (EN.Certificate.SharedKeys.v10980, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 209), mark158, mark209, template426, [
       (EN.Certificate.SharedKeys.v10993, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 210), mark158, mark210, template426, [
       (EN.Certificate.SharedKeys.v10974, maskMove50)]⟩] (by checked_rfl)

end Representatives18400

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0020 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18432


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 158), (blockIndex 211), mark158, mark211, template426, [
      (EN.Certificate.SharedKeys.v10986, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 212), mark158, mark212, template426, [
       (EN.Certificate.SharedKeys.v10980, maskMove52)]⟩,
     ⟨(blockIndex 158), (blockIndex 215), mark158, mark215, template426, [
       (EN.Certificate.SharedKeys.v10993, maskMove52)]⟩,
     ⟨(blockIndex 158), (blockIndex 216), mark158, mark216, template427, [
       (EN.Certificate.SharedKeys.v13396, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 218), mark158, mark218, template427, [
       (EN.Certificate.SharedKeys.v13412, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 219), mark158, mark219, template427, [
       (EN.Certificate.SharedKeys.v13408, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 220), mark158, mark220, template427, [
       (EN.Certificate.SharedKeys.v13391, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 221), mark158, mark221, template427, [
       (EN.Certificate.SharedKeys.v13403, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 222), mark158, mark222, template427, [
       (EN.Certificate.SharedKeys.v13396, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 225), mark158, mark225, template427, [
       (EN.Certificate.SharedKeys.v13412, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 226), mark158, mark226, template428, [
       (EN.Certificate.SharedKeys.v12790, maskMove62)]⟩,
     ⟨(blockIndex 158), (blockIndex 228), mark158, mark228, template428, [
       (EN.Certificate.SharedKeys.v12813, maskMove62)]⟩,
     ⟨(blockIndex 158), (blockIndex 229), mark158, mark229, template428, [
       (EN.Certificate.SharedKeys.v12827, maskMove62)]⟩,
     ⟨(blockIndex 158), (blockIndex 230), mark158, mark230, template428, [
       (EN.Certificate.SharedKeys.v12794, maskMove64)]⟩,
     ⟨(blockIndex 158), (blockIndex 232), mark158, mark232, template428, [
       (EN.Certificate.SharedKeys.v12816, maskMove64)]⟩,
     ⟨(blockIndex 158), (blockIndex 233), mark158, mark233, template428, [
       (EN.Certificate.SharedKeys.v12823, maskMove62)]⟩,
     ⟨(blockIndex 158), (blockIndex 234), mark158, mark234, template429, [
       (EN.Certificate.SharedKeys.v12923, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 236), mark158, mark236, template429, [
       (EN.Certificate.SharedKeys.v12955, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 237), mark158, mark237, template429, [
       (EN.Certificate.SharedKeys.v12869, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 238), mark158, mark238, template429, [
       (EN.Certificate.SharedKeys.v13025, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 239), mark158, mark239, template429, [
       (EN.Certificate.SharedKeys.v13018, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 241), mark158, mark241, template429, [
       (EN.Certificate.SharedKeys.v12980, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 242), mark158, mark242, template429, [
       (EN.Certificate.SharedKeys.v12999, maskMove66)]⟩,
     ⟨(blockIndex 158), (blockIndex 243), mark158, mark243, template430, [
       (EN.Certificate.SharedKeys.v13506, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 244), mark158, mark244, template430, [
       (EN.Certificate.SharedKeys.v13553, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 245), mark158, mark245, template430, [
       (EN.Certificate.SharedKeys.v13586, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 246), mark158, mark246, template430, [
       (EN.Certificate.SharedKeys.v13600, maskMove69)]⟩,
     ⟨(blockIndex 158), (blockIndex 247), mark158, mark247, template430, [
       (EN.Certificate.SharedKeys.v13607, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 248), mark158, mark248, template430, [
       (EN.Certificate.SharedKeys.v13499, maskMove69)]⟩,
     ⟨(blockIndex 158), (blockIndex 249), mark158, mark249, template430, [
       (EN.Certificate.SharedKeys.v13612, maskMove69)]⟩,
     ⟨(blockIndex 158), (blockIndex 250), mark158, mark250, template430, [
       (EN.Certificate.SharedKeys.v13546, maskMove69)]⟩,
     ⟨(blockIndex 158), (blockIndex 251), mark158, mark251, template430, [
       (EN.Certificate.SharedKeys.v13579, maskMove69)]⟩] (by checked_rfl)

end Representatives18432

namespace Representatives18464


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 158), (blockIndex 252), mark158, mark252, template431, [
      (EN.Certificate.SharedKeys.v13709, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 253), mark158, mark253, template431, [
       (EN.Certificate.SharedKeys.v13756, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 254), mark158, mark254, template431, [
       (EN.Certificate.SharedKeys.v13789, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 255), mark158, mark255, template431, [
       (EN.Certificate.SharedKeys.v13650, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 256), mark158, mark256, template431, [
       (EN.Certificate.SharedKeys.v13803, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 257), mark158, mark257, template431, [
       (EN.Certificate.SharedKeys.v13810, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 258), mark158, mark258, template431, [
       (EN.Certificate.SharedKeys.v13702, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 259), mark158, mark259, template431, [
       (EN.Certificate.SharedKeys.v13815, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 260), mark158, mark260, template431, [
       (EN.Certificate.SharedKeys.v13749, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 261), mark158, mark261, template431, [
       (EN.Certificate.SharedKeys.v13782, maskMove71)]⟩,
     ⟨(blockIndex 158), (blockIndex 281), mark158, mark281, template434, [
       (EN.Certificate.SharedKeys.v13986, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 283), mark158, mark283, template434, [
       (EN.Certificate.SharedKeys.v14013, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 284), mark158, mark284, template434, [
       (EN.Certificate.SharedKeys.v14026, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 285), mark158, mark285, template434, [
       (EN.Certificate.SharedKeys.v14032, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 286), mark158, mark286, template434, [
       (EN.Certificate.SharedKeys.v13875, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 289), mark158, mark289, template434, [
       (EN.Certificate.SharedKeys.v13921, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 290), mark158, mark290, template434, [
       (EN.Certificate.SharedKeys.v13953, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 291), mark158, mark291, template435, [
       (EN.Certificate.SharedKeys.v14262, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 293), mark158, mark293, template435, [
       (EN.Certificate.SharedKeys.v14289, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 294), mark158, mark294, template435, [
       (EN.Certificate.SharedKeys.v14090, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 295), mark158, mark295, template435, [
       (EN.Certificate.SharedKeys.v14302, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 296), mark158, mark296, template435, [
       (EN.Certificate.SharedKeys.v14308, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 297), mark158, mark297, template435, [
       (EN.Certificate.SharedKeys.v14151, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 300), mark158, mark300, template435, [
       (EN.Certificate.SharedKeys.v14197, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 301), mark158, mark301, template435, [
       (EN.Certificate.SharedKeys.v14229, maskMove78)]⟩,
     ⟨(blockIndex 159), (blockIndex 159), mark159, mark159, template436, [
       (EN.Certificate.SharedKeys.v17777, maskMove624), (EN.Certificate.SharedKeys.v32032,
       maskMove1406)]⟩,
     ⟨(blockIndex 159), (blockIndex 160), mark159, mark160, template437, [
       (EN.Certificate.SharedKeys.v08615, maskMove38)]⟩,
     ⟨(blockIndex 159), (blockIndex 161), mark159, mark161, template436, [
       (EN.Certificate.SharedKeys.v17779, maskMove624), (EN.Certificate.SharedKeys.v32034,
       maskMove1406)]⟩,
     ⟨(blockIndex 159), (blockIndex 164), mark159, mark164, template436, [
       (EN.Certificate.SharedKeys.v17774, maskMove625), (EN.Certificate.SharedKeys.v32035,
       maskMove1407)]⟩,
     ⟨(blockIndex 159), (blockIndex 165), mark159, mark165, template438, [
       (EN.Certificate.SharedKeys.v22699, maskMove626), (EN.Certificate.SharedKeys.v38132,
       maskMove1408)]⟩,
     ⟨(blockIndex 159), (blockIndex 167), mark159, mark167, template438, [
       (EN.Certificate.SharedKeys.v22683, maskMove626), (EN.Certificate.SharedKeys.v38135,
       maskMove1408)]⟩,
     ⟨(blockIndex 159), (blockIndex 168), mark159, mark168, template438, [
       (EN.Certificate.SharedKeys.v22703, maskMove626), (EN.Certificate.SharedKeys.v38135,
       maskMove1409)]⟩] (by checked_rfl)

end Representatives18464

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18496


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 169), mark159, mark169, template438, [
      (EN.Certificate.SharedKeys.v22705, maskMove626), (EN.Certificate.SharedKeys.v38131,
      maskMove1408)]⟩,
     ⟨(blockIndex 159), (blockIndex 170), mark159, mark170, template438, [
       (EN.Certificate.SharedKeys.v22706, maskMove626), (EN.Certificate.SharedKeys.v38133,
       maskMove1408)]⟩,
     ⟨(blockIndex 159), (blockIndex 172), mark159, mark172, template438, [
       (EN.Certificate.SharedKeys.v22689, maskMove626), (EN.Certificate.SharedKeys.v38134,
       maskMove1408)]⟩,
     ⟨(blockIndex 159), (blockIndex 173), mark159, mark173, template439, [
       (EN.Certificate.SharedKeys.v19530, maskMove630), (EN.Certificate.SharedKeys.v32157,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 174), mark159, mark174, template439, [
       (EN.Certificate.SharedKeys.v19533, maskMove630), (EN.Certificate.SharedKeys.v32159,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 175), mark159, mark175, template439, [
       (EN.Certificate.SharedKeys.v19508, maskMove630), (EN.Certificate.SharedKeys.v32163,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 176), mark159, mark176, template439, [
       (EN.Certificate.SharedKeys.v19529, maskMove630), (EN.Certificate.SharedKeys.v32155,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 177), mark159, mark177, template439, [
       (EN.Certificate.SharedKeys.v19531, maskMove630), (EN.Certificate.SharedKeys.v32158,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 178), mark159, mark178, template439, [
       (EN.Certificate.SharedKeys.v19532, maskMove630), (EN.Certificate.SharedKeys.v32156,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 179), mark159, mark179, template439, [
       (EN.Certificate.SharedKeys.v19534, maskMove630), (EN.Certificate.SharedKeys.v32160,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 180), mark159, mark180, template439, [
       (EN.Certificate.SharedKeys.v19516, maskMove630), (EN.Certificate.SharedKeys.v32161,
       maskMove1418)]⟩,
     ⟨(blockIndex 159), (blockIndex 181), mark159, mark181, template440, [
       (EN.Certificate.SharedKeys.v26746, maskMove632), (EN.Certificate.SharedKeys.v38148,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 182), mark159, mark182, template440, [
       (EN.Certificate.SharedKeys.v26749, maskMove632), (EN.Certificate.SharedKeys.v38150,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 183), mark159, mark183, template440, [
       (EN.Certificate.SharedKeys.v26721, maskMove632), (EN.Certificate.SharedKeys.v38155,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 184), mark159, mark184, template440, [
       (EN.Certificate.SharedKeys.v26751, maskMove632), (EN.Certificate.SharedKeys.v38153,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 185), mark159, mark185, template440, [
       (EN.Certificate.SharedKeys.v26745, maskMove632), (EN.Certificate.SharedKeys.v38146,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 186), mark159, mark186, template440, [
       (EN.Certificate.SharedKeys.v26748, maskMove632), (EN.Certificate.SharedKeys.v38149,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 187), mark159, mark187, template440, [
       (EN.Certificate.SharedKeys.v26747, maskMove632), (EN.Certificate.SharedKeys.v38147,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 188), mark159, mark188, template440, [
       (EN.Certificate.SharedKeys.v26750, maskMove632), (EN.Certificate.SharedKeys.v38151,
       maskMove1421)]⟩,
     ⟨(blockIndex 159), (blockIndex 189), mark159, mark189, template440, [
       (EN.Certificate.SharedKeys.v26730, maskMove632), (EN.Certificate.SharedKeys.v38152,
       maskMove1422)]⟩,
     ⟨(blockIndex 159), (blockIndex 207), mark159, mark207, template443, [
       (EN.Certificate.SharedKeys.v20943, maskMove648), (EN.Certificate.SharedKeys.v33121,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 209), mark159, mark209, template443, [
       (EN.Certificate.SharedKeys.v20934, maskMove648), (EN.Certificate.SharedKeys.v33125,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 210), mark159, mark210, template443, [
       (EN.Certificate.SharedKeys.v20942, maskMove648), (EN.Certificate.SharedKeys.v33119,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 211), mark159, mark211, template443, [
       (EN.Certificate.SharedKeys.v20944, maskMove648), (EN.Certificate.SharedKeys.v33122,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 212), mark159, mark212, template443, [
       (EN.Certificate.SharedKeys.v20943, maskMove650), (EN.Certificate.SharedKeys.v33120,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 215), mark159, mark215, template443, [
       (EN.Certificate.SharedKeys.v20934, maskMove650), (EN.Certificate.SharedKeys.v33123,
       maskMove1440)]⟩,
     ⟨(blockIndex 159), (blockIndex 216), mark159, mark216, template444, [
       (EN.Certificate.SharedKeys.v30762, maskMove654), (EN.Certificate.SharedKeys.v38225,
       maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 218), mark159, mark218, template444, [
       (EN.Certificate.SharedKeys.v30751, maskMove654), (EN.Certificate.SharedKeys.v38217,
       maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 219), mark159, mark219, template444, [
       (EN.Certificate.SharedKeys.v30764, maskMove654), (EN.Certificate.SharedKeys.v38206,
       maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 220), mark159, mark220, template444, [
       (EN.Certificate.SharedKeys.v30761, maskMove654), (EN.Certificate.SharedKeys.v38224,
       maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 221), mark159, mark221, template444, [
       (EN.Certificate.SharedKeys.v30763, maskMove654), (EN.Certificate.SharedKeys.v38226,
       maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 222), mark159, mark222, template444, [
       (EN.Certificate.SharedKeys.v30762, maskMove656), (EN.Certificate.SharedKeys.v38197,
       maskMove1448)]⟩] (by checked_rfl)

end Representatives18496

namespace Representatives18528


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 225), mark159, mark225, template444, [
      (EN.Certificate.SharedKeys.v30751, maskMove656), (EN.Certificate.SharedKeys.v38188,
      maskMove1448)]⟩,
     ⟨(blockIndex 159), (blockIndex 226), mark159, mark226, template445, [
       (EN.Certificate.SharedKeys.v22913, maskMove679), (EN.Certificate.SharedKeys.v38251,
       maskMove1475)]⟩,
     ⟨(blockIndex 159), (blockIndex 228), mark159, mark228, template445, [
       (EN.Certificate.SharedKeys.v22890, maskMove679), (EN.Certificate.SharedKeys.v38242,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 229), mark159, mark229, template445, [
       (EN.Certificate.SharedKeys.v22912, maskMove679), (EN.Certificate.SharedKeys.v38250,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 230), mark159, mark230, template445, [
       (EN.Certificate.SharedKeys.v22906, maskMove679), (EN.Certificate.SharedKeys.v38251,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 232), mark159, mark232, template445, [
       (EN.Certificate.SharedKeys.v22910, maskMove679), (EN.Certificate.SharedKeys.v38242,
       maskMove1475)]⟩,
     ⟨(blockIndex 159), (blockIndex 233), mark159, mark233, template445, [
       (EN.Certificate.SharedKeys.v22896, maskMove679), (EN.Certificate.SharedKeys.v38236,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 234), mark159, mark234, template446, [
       (EN.Certificate.SharedKeys.v30444, maskMove683), (EN.Certificate.SharedKeys.v38486,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 236), mark159, mark236, template446, [
       (EN.Certificate.SharedKeys.v30424, maskMove683), (EN.Certificate.SharedKeys.v38478,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 237), mark159, mark237, template446, [
       (EN.Certificate.SharedKeys.v30448, maskMove683), (EN.Certificate.SharedKeys.v38460,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 238), mark159, mark238, template446, [
       (EN.Certificate.SharedKeys.v30455, maskMove683), (EN.Certificate.SharedKeys.v38485,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 239), mark159, mark239, template446, [
       (EN.Certificate.SharedKeys.v30452, maskMove683), (EN.Certificate.SharedKeys.v38487,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 241), mark159, mark241, template446, [
       (EN.Certificate.SharedKeys.v30454, maskMove683), (EN.Certificate.SharedKeys.v38467,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 242), mark159, mark242, template446, [
       (EN.Certificate.SharedKeys.v30431, maskMove683), (EN.Certificate.SharedKeys.v38452,
       maskMove1483)]⟩,
     ⟨(blockIndex 159), (blockIndex 243), mark159, mark243, template447, [
       (EN.Certificate.SharedKeys.v27001, maskMove693), (EN.Certificate.SharedKeys.v38339,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 244), mark159, mark244, template447, [
       (EN.Certificate.SharedKeys.v27003, maskMove693), (EN.Certificate.SharedKeys.v38341,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 245), mark159, mark245, template447, [
       (EN.Certificate.SharedKeys.v26987, maskMove692), (EN.Certificate.SharedKeys.v38327,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 246), mark159, mark246, template447, [
       (EN.Certificate.SharedKeys.v26998, maskMove693), (EN.Certificate.SharedKeys.v38338,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 247), mark159, mark247, template447, [
       (EN.Certificate.SharedKeys.v26999, maskMove693), (EN.Certificate.SharedKeys.v38340,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 248), mark159, mark248, template447, [
       (EN.Certificate.SharedKeys.v27000, maskMove693), (EN.Certificate.SharedKeys.v38303,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 249), mark159, mark249, template447, [
       (EN.Certificate.SharedKeys.v27002, maskMove693), (EN.Certificate.SharedKeys.v38342,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 250), mark159, mark250, template447, [
       (EN.Certificate.SharedKeys.v27004, maskMove693), (EN.Certificate.SharedKeys.v38312,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 251), mark159, mark251, template447, [
       (EN.Certificate.SharedKeys.v26986, maskMove693), (EN.Certificate.SharedKeys.v38293,
       maskMove1495)]⟩,
     ⟨(blockIndex 159), (blockIndex 252), mark159, mark252, template448, [
       (EN.Certificate.SharedKeys.v36799, maskMove695), (EN.Certificate.SharedKeys.v38596,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 253), mark159, mark253, template448, [
       (EN.Certificate.SharedKeys.v36808, maskMove696), (EN.Certificate.SharedKeys.v38598,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 254), mark159, mark254, template448, [
       (EN.Certificate.SharedKeys.v36785, maskMove695), (EN.Certificate.SharedKeys.v38584,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 255), mark159, mark255, template448, [
       (EN.Certificate.SharedKeys.v36806, maskMove696), (EN.Certificate.SharedKeys.v38560,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 256), mark159, mark256, template448, [
       (EN.Certificate.SharedKeys.v36804, maskMove696), (EN.Certificate.SharedKeys.v38595,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 257), mark159, mark257, template448, [
       (EN.Certificate.SharedKeys.v36805, maskMove695), (EN.Certificate.SharedKeys.v38597,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 258), mark159, mark258, template448, [
       (EN.Certificate.SharedKeys.v36797, maskMove696), (EN.Certificate.SharedKeys.v38550,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 259), mark159, mark259, template448, [
       (EN.Certificate.SharedKeys.v36809, maskMove696), (EN.Certificate.SharedKeys.v38599,
       maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 260), mark159, mark260, template448, [
       (EN.Certificate.SharedKeys.v36807, maskMove696), (EN.Certificate.SharedKeys.v38569,
       maskMove1499)]⟩] (by checked_rfl)

end Representatives18528

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 228), mark11, mark228, template101, [
      (EN.Certificate.SharedKeys.v22335, maskMove466), (EN.Certificate.SharedKeys.v23784,
      maskMove1217)]⟩,
     ⟨(blockIndex 11), (blockIndex 229), mark11, mark229, template101, [
       (EN.Certificate.SharedKeys.v22340, maskMove466), (EN.Certificate.SharedKeys.v23790,
       maskMove1217)]⟩,
     ⟨(blockIndex 11), (blockIndex 230), mark11, mark230, template101, [
       (EN.Certificate.SharedKeys.v22339, maskMove466), (EN.Certificate.SharedKeys.v23789,
       maskMove1217)]⟩,
     ⟨(blockIndex 11), (blockIndex 232), mark11, mark232, template101, [
       (EN.Certificate.SharedKeys.v22337, maskMove466), (EN.Certificate.SharedKeys.v23786,
       maskMove1217)]⟩,
     ⟨(blockIndex 11), (blockIndex 233), mark11, mark233, template101, [
       (EN.Certificate.SharedKeys.v22338, maskMove466), (EN.Certificate.SharedKeys.v23787,
       maskMove1217)]⟩,
     ⟨(blockIndex 11), (blockIndex 234), mark11, mark234, template102, [
       (EN.Certificate.SharedKeys.v22367, maskMove468), (EN.Certificate.SharedKeys.v23812,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 236), mark11, mark236, template102, [
       (EN.Certificate.SharedKeys.v22374, maskMove468), (EN.Certificate.SharedKeys.v23818,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 237), mark11, mark237, template102, [
       (EN.Certificate.SharedKeys.v22359, maskMove468), (EN.Certificate.SharedKeys.v23805,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 238), mark11, mark238, template102, [
       (EN.Certificate.SharedKeys.v22379, maskMove468), (EN.Certificate.SharedKeys.v23824,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 239), mark11, mark239, template102, [
       (EN.Certificate.SharedKeys.v22378, maskMove468), (EN.Certificate.SharedKeys.v23823,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 241), mark11, mark241, template102, [
       (EN.Certificate.SharedKeys.v22376, maskMove468), (EN.Certificate.SharedKeys.v23820,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 242), mark11, mark242, template102, [
       (EN.Certificate.SharedKeys.v22377, maskMove468), (EN.Certificate.SharedKeys.v23821,
       maskMove1220)]⟩,
     ⟨(blockIndex 11), (blockIndex 243), mark11, mark243, template103, [
       (EN.Certificate.SharedKeys.v22957, maskMove475), (EN.Certificate.SharedKeys.v23958,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 244), mark11, mark244, template103, [
       (EN.Certificate.SharedKeys.v22966, maskMove475), (EN.Certificate.SharedKeys.v23966,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 245), mark11, mark245, template103, [
       (EN.Certificate.SharedKeys.v22974, maskMove475), (EN.Certificate.SharedKeys.v23972,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 246), mark11, mark246, template103, [
       (EN.Certificate.SharedKeys.v22980, maskMove475), (EN.Certificate.SharedKeys.v23977,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 247), mark11, mark247, template103, [
       (EN.Certificate.SharedKeys.v22979, maskMove475), (EN.Certificate.SharedKeys.v23976,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 248), mark11, mark248, template103, [
       (EN.Certificate.SharedKeys.v22976, maskMove475), (EN.Certificate.SharedKeys.v23961,
       maskMove1229)]⟩,
     ⟨(blockIndex 11), (blockIndex 249), mark11, mark249, template103, [
       (EN.Certificate.SharedKeys.v22981, maskMove475), (EN.Certificate.SharedKeys.v23978,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 250), mark11, mark250, template103, [
       (EN.Certificate.SharedKeys.v22977, maskMove475), (EN.Certificate.SharedKeys.v23968,
       maskMove1229)]⟩,
     ⟨(blockIndex 11), (blockIndex 251), mark11, mark251, template103, [
       (EN.Certificate.SharedKeys.v22978, maskMove475), (EN.Certificate.SharedKeys.v23974,
       maskMove1227)]⟩,
     ⟨(blockIndex 11), (blockIndex 252), mark11, mark252, template104, [
       (EN.Certificate.SharedKeys.v23023, maskMove476), (EN.Certificate.SharedKeys.v23991,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 253), mark11, mark253, template104, [
       (EN.Certificate.SharedKeys.v23032, maskMove476), (EN.Certificate.SharedKeys.v23999,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 254), mark11, mark254, template104, [
       (EN.Certificate.SharedKeys.v23040, maskMove476), (EN.Certificate.SharedKeys.v24005,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 255), mark11, mark255, template104, [
       (EN.Certificate.SharedKeys.v23013, maskMove476), (EN.Certificate.SharedKeys.v23986,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 256), mark11, mark256, template104, [
       (EN.Certificate.SharedKeys.v23046, maskMove476), (EN.Certificate.SharedKeys.v24010,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 257), mark11, mark257, template104, [
       (EN.Certificate.SharedKeys.v23045, maskMove476), (EN.Certificate.SharedKeys.v24009,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 258), mark11, mark258, template104, [
       (EN.Certificate.SharedKeys.v23042, maskMove476), (EN.Certificate.SharedKeys.v23994,
       maskMove1233)]⟩,
     ⟨(blockIndex 11), (blockIndex 259), mark11, mark259, template104, [
       (EN.Certificate.SharedKeys.v23047, maskMove476), (EN.Certificate.SharedKeys.v24011,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 260), mark11, mark260, template104, [
       (EN.Certificate.SharedKeys.v23043, maskMove476), (EN.Certificate.SharedKeys.v24001,
       maskMove1233)]⟩,
     ⟨(blockIndex 11), (blockIndex 261), mark11, mark261, template104, [
       (EN.Certificate.SharedKeys.v23044, maskMove476), (EN.Certificate.SharedKeys.v24007,
       maskMove1231)]⟩,
     ⟨(blockIndex 11), (blockIndex 281), mark11, mark281, template107, [
       (EN.Certificate.SharedKeys.v23330, maskMove504), (EN.Certificate.SharedKeys.v24041,
       maskMove1267)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 283), mark11, mark283, template107, [
      (EN.Certificate.SharedKeys.v23339, maskMove504), (EN.Certificate.SharedKeys.v24045,
      maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 284), mark11, mark284, template107, [
       (EN.Certificate.SharedKeys.v23344, maskMove504), (EN.Certificate.SharedKeys.v24047,
       maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 285), mark11, mark285, template107, [
       (EN.Certificate.SharedKeys.v23345, maskMove504), (EN.Certificate.SharedKeys.v24048,
       maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 286), mark11, mark286, template107, [
       (EN.Certificate.SharedKeys.v23341, maskMove504), (EN.Certificate.SharedKeys.v24022,
       maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 289), mark11, mark289, template107, [
       (EN.Certificate.SharedKeys.v23342, maskMove504), (EN.Certificate.SharedKeys.v24029,
       maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 290), mark11, mark290, template107, [
       (EN.Certificate.SharedKeys.v23343, maskMove504), (EN.Certificate.SharedKeys.v24035,
       maskMove1267)]⟩,
     ⟨(blockIndex 11), (blockIndex 291), mark11, mark291, template108, [
       (EN.Certificate.SharedKeys.v23381, maskMove506), (EN.Certificate.SharedKeys.v24086,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 293), mark11, mark293, template108, [
       (EN.Certificate.SharedKeys.v23390, maskMove506), (EN.Certificate.SharedKeys.v24090,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 294), mark11, mark294, template108, [
       (EN.Certificate.SharedKeys.v23372, maskMove506), (EN.Certificate.SharedKeys.v24058,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 295), mark11, mark295, template108, [
       (EN.Certificate.SharedKeys.v23395, maskMove506), (EN.Certificate.SharedKeys.v24092,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 296), mark11, mark296, template108, [
       (EN.Certificate.SharedKeys.v23396, maskMove506), (EN.Certificate.SharedKeys.v24093,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 297), mark11, mark297, template108, [
       (EN.Certificate.SharedKeys.v23392, maskMove506), (EN.Certificate.SharedKeys.v24067,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 300), mark11, mark300, template108, [
       (EN.Certificate.SharedKeys.v23393, maskMove506), (EN.Certificate.SharedKeys.v24074,
       maskMove1270)]⟩,
     ⟨(blockIndex 11), (blockIndex 301), mark11, mark301, template108, [
       (EN.Certificate.SharedKeys.v23394, maskMove506), (EN.Certificate.SharedKeys.v24080,
       maskMove1270)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template73, [
       (EN.Certificate.SharedKeys.v16159, maskMove84), (EN.Certificate.SharedKeys.v21710,
       maskMove830)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template74, [
       (EN.Certificate.SharedKeys.v04612, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template73, [
       (EN.Certificate.SharedKeys.v16160, maskMove82), (EN.Certificate.SharedKeys.v21713,
       maskMove830)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), mark12, mark15, template74, [
       (EN.Certificate.SharedKeys.v04619, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 16), mark12, mark16, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove82), (EN.Certificate.SharedKeys.v21714,
       maskMove830)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template75, [
       (EN.Certificate.SharedKeys.v04576, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template76, [
       (EN.Certificate.SharedKeys.v16439, maskMove86), (EN.Certificate.SharedKeys.v22228,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), mark12, mark21, template75, [
       (EN.Certificate.SharedKeys.v04575, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), mark12, mark22, template76, [
       (EN.Certificate.SharedKeys.v16445, maskMove86), (EN.Certificate.SharedKeys.v22236,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 23), mark12, mark23, template75, [
       (EN.Certificate.SharedKeys.v04605, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 24), mark12, mark24, template76, [
       (EN.Certificate.SharedKeys.v16451, maskMove85), (EN.Certificate.SharedKeys.v22244,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), mark12, mark25, template75, [
       (EN.Certificate.SharedKeys.v04611, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), mark12, mark26, template76, [
       (EN.Certificate.SharedKeys.v16452, maskMove86), (EN.Certificate.SharedKeys.v22247,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), mark12, mark27, template75, [
       (EN.Certificate.SharedKeys.v04618, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), mark12, mark28, template76, [
       (EN.Certificate.SharedKeys.v16453, maskMove86), (EN.Certificate.SharedKeys.v22248,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 29), mark12, mark29, template76, [
       (EN.Certificate.SharedKeys.v16454, maskMove86), (EN.Certificate.SharedKeys.v22245,
       maskMove832)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), mark12, mark30, template75, [
       (EN.Certificate.SharedKeys.v04617, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template76, [
       (EN.Certificate.SharedKeys.v16455, maskMove86), (EN.Certificate.SharedKeys.v22249,
       maskMove832)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18560


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 261), mark159, mark261, template448, [
      (EN.Certificate.SharedKeys.v36783, maskMove696), (EN.Certificate.SharedKeys.v38539,
      maskMove1499)]⟩,
     ⟨(blockIndex 159), (blockIndex 281), mark159, mark281, template451, [
       (EN.Certificate.SharedKeys.v30999, maskMove740), (EN.Certificate.SharedKeys.v38438,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 283), mark159, mark283, template451, [
       (EN.Certificate.SharedKeys.v30985, maskMove740), (EN.Certificate.SharedKeys.v38430,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 284), mark159, mark284, template451, [
       (EN.Certificate.SharedKeys.v30996, maskMove740), (EN.Certificate.SharedKeys.v38437,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 285), mark159, mark285, template451, [
       (EN.Certificate.SharedKeys.v30998, maskMove740), (EN.Certificate.SharedKeys.v38439,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 286), mark159, mark286, template451, [
       (EN.Certificate.SharedKeys.v30997, maskMove740), (EN.Certificate.SharedKeys.v38410,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 289), mark159, mark289, template451, [
       (EN.Certificate.SharedKeys.v31000, maskMove740), (EN.Certificate.SharedKeys.v38419,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 290), mark159, mark290, template451, [
       (EN.Certificate.SharedKeys.v30978, maskMove740), (EN.Certificate.SharedKeys.v38401,
       maskMove1538)]⟩,
     ⟨(blockIndex 159), (blockIndex 291), mark159, mark291, template452, [
       (EN.Certificate.SharedKeys.v37916, maskMove744), (EN.Certificate.SharedKeys.v38714,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 293), mark159, mark293, template452, [
       (EN.Certificate.SharedKeys.v37887, maskMove744), (EN.Certificate.SharedKeys.v38706,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 294), mark159, mark294, template452, [
       (EN.Certificate.SharedKeys.v37908, maskMove744), (EN.Certificate.SharedKeys.v38688,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 295), mark159, mark295, template452, [
       (EN.Certificate.SharedKeys.v37915, maskMove744), (EN.Certificate.SharedKeys.v38713,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 296), mark159, mark296, template452, [
       (EN.Certificate.SharedKeys.v37917, maskMove744), (EN.Certificate.SharedKeys.v38715,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 297), mark159, mark297, template452, [
       (EN.Certificate.SharedKeys.v37901, maskMove744), (EN.Certificate.SharedKeys.v38678,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 300), mark159, mark300, template452, [
       (EN.Certificate.SharedKeys.v37912, maskMove744), (EN.Certificate.SharedKeys.v38695,
       maskMove1543)]⟩,
     ⟨(blockIndex 159), (blockIndex 301), mark159, mark301, template452, [
       (EN.Certificate.SharedKeys.v37879, maskMove744), (EN.Certificate.SharedKeys.v38668,
       maskMove1543)]⟩,
     ⟨(blockIndex 160), (blockIndex 160), mark160, mark160, template419, [
       (EN.Certificate.SharedKeys.v02241, maskMove0)]⟩,
     ⟨(blockIndex 160), (blockIndex 161), mark160, mark161, template420, [
       (EN.Certificate.SharedKeys.v08649, maskMove38)]⟩,
     ⟨(blockIndex 160), (blockIndex 162), mark160, mark162, template419, [
       (EN.Certificate.SharedKeys.v02262, maskMove0)]⟩,
     ⟨(blockIndex 160), (blockIndex 163), mark160, mark163, template420, [
       (EN.Certificate.SharedKeys.v08655, maskMove38)]⟩,
     ⟨(blockIndex 160), (blockIndex 164), mark160, mark164, template420, [
       (EN.Certificate.SharedKeys.v08595, maskMove38)]⟩,
     ⟨(blockIndex 160), (blockIndex 165), mark160, mark165, template421, [
       (EN.Certificate.SharedKeys.v12396, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 166), mark160, mark166, template421, [
       (EN.Certificate.SharedKeys.v12402, maskMove43)]⟩,
     ⟨(blockIndex 160), (blockIndex 167), mark160, mark167, template421, [
       (EN.Certificate.SharedKeys.v12370, maskMove40)]⟩,
     ⟨(blockIndex 160), (blockIndex 168), mark160, mark168, template421, [
       (EN.Certificate.SharedKeys.v12366, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 169), mark160, mark169, template421, [
       (EN.Certificate.SharedKeys.v12429, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 170), mark160, mark170, template421, [
       (EN.Certificate.SharedKeys.v12435, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 171), mark160, mark171, template421, [
       (EN.Certificate.SharedKeys.v12441, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 172), mark160, mark172, template421, [
       (EN.Certificate.SharedKeys.v12418, maskMove41)]⟩,
     ⟨(blockIndex 160), (blockIndex 173), mark160, mark173, template422, [
       (EN.Certificate.SharedKeys.v09873, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 174), mark160, mark174, template422, [
       (EN.Certificate.SharedKeys.v09957, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 175), mark160, mark175, template422, [
       (EN.Certificate.SharedKeys.v09971, maskMove44)]⟩] (by checked_rfl)

end Representatives18560

namespace Representatives18592


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 176), mark160, mark176, template422, [
      (EN.Certificate.SharedKeys.v09824, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 177), mark160, mark177, template422, [
       (EN.Certificate.SharedKeys.v09950, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 178), mark160, mark178, template422, [
       (EN.Certificate.SharedKeys.v09915, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 179), mark160, mark179, template422, [
       (EN.Certificate.SharedKeys.v09964, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 180), mark160, mark180, template422, [
       (EN.Certificate.SharedKeys.v09978, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 181), mark160, mark181, template423, [
       (EN.Certificate.SharedKeys.v12659, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 182), mark160, mark182, template423, [
       (EN.Certificate.SharedKeys.v12697, maskMove45)]⟩,
     ⟨(blockIndex 160), (blockIndex 183), mark160, mark183, template423, [
       (EN.Certificate.SharedKeys.v12725, maskMove45)]⟩,
     ⟨(blockIndex 160), (blockIndex 184), mark160, mark184, template423, [
       (EN.Certificate.SharedKeys.v12633, maskMove45)]⟩,
     ⟨(blockIndex 160), (blockIndex 185), mark160, mark185, template423, [
       (EN.Certificate.SharedKeys.v12609, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 186), mark160, mark186, template423, [
       (EN.Certificate.SharedKeys.v12712, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 187), mark160, mark187, template423, [
       (EN.Certificate.SharedKeys.v12680, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 188), mark160, mark188, template423, [
       (EN.Certificate.SharedKeys.v12719, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 189), mark160, mark189, template423, [
       (EN.Certificate.SharedKeys.v12730, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 190), mark160, mark190, template424, [
       (EN.Certificate.SharedKeys.v09992, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 191), mark160, mark191, template424, [
       (EN.Certificate.SharedKeys.v09887, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 192), mark160, mark192, template424, [
       (EN.Certificate.SharedKeys.v10020, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 193), mark160, mark193, template424, [
       (EN.Certificate.SharedKeys.v09838, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 194), mark160, mark194, template424, [
       (EN.Certificate.SharedKeys.v10013, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 195), mark160, mark195, template424, [
       (EN.Certificate.SharedKeys.v09964, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 196), mark160, mark196, template424, [
       (EN.Certificate.SharedKeys.v09929, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 197), mark160, mark197, template424, [
       (EN.Certificate.SharedKeys.v10027, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 198), mark160, mark198, template425, [
       (EN.Certificate.SharedKeys.v12704, maskMove48)]⟩,
     ⟨(blockIndex 160), (blockIndex 199), mark160, mark199, template425, [
       (EN.Certificate.SharedKeys.v12666, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 200), mark160, mark200, template425, [
       (EN.Certificate.SharedKeys.v12729, maskMove48)]⟩,
     ⟨(blockIndex 160), (blockIndex 201), mark160, mark201, template425, [
       (EN.Certificate.SharedKeys.v12640, maskMove48)]⟩,
     ⟨(blockIndex 160), (blockIndex 202), mark160, mark202, template425, [
       (EN.Certificate.SharedKeys.v12623, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 203), mark160, mark203, template425, [
       (EN.Certificate.SharedKeys.v12737, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 204), mark160, mark204, template425, [
       (EN.Certificate.SharedKeys.v12719, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 205), mark160, mark205, template425, [
       (EN.Certificate.SharedKeys.v12691, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 206), mark160, mark206, template425, [
       (EN.Certificate.SharedKeys.v12743, maskMove48)]⟩,
     ⟨(blockIndex 160), (blockIndex 207), mark160, mark207, template426, [
       (EN.Certificate.SharedKeys.v11012, maskMove50)]⟩] (by checked_rfl)

end Representatives18592

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18624


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 208), mark160, mark208, template426, [
      (EN.Certificate.SharedKeys.v11030, maskMove51)]⟩,
     ⟨(blockIndex 160), (blockIndex 209), mark160, mark209, template426, [
       (EN.Certificate.SharedKeys.v11062, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 210), mark160, mark210, template426, [
       (EN.Certificate.SharedKeys.v10986, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 211), mark160, mark211, template426, [
       (EN.Certificate.SharedKeys.v11050, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 212), mark160, mark212, template426, [
       (EN.Certificate.SharedKeys.v11012, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 213), mark160, mark213, template426, [
       (EN.Certificate.SharedKeys.v11056, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 214), mark160, mark214, template426, [
       (EN.Certificate.SharedKeys.v11030, maskMove53)]⟩,
     ⟨(blockIndex 160), (blockIndex 215), mark160, mark215, template426, [
       (EN.Certificate.SharedKeys.v11062, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 216), mark160, mark216, template427, [
       (EN.Certificate.SharedKeys.v13428, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 217), mark160, mark217, template427, [
       (EN.Certificate.SharedKeys.v13438, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 218), mark160, mark218, template427, [
       (EN.Certificate.SharedKeys.v13455, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 219), mark160, mark219, template427, [
       (EN.Certificate.SharedKeys.v13411, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 220), mark160, mark220, template427, [
       (EN.Certificate.SharedKeys.v13403, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 221), mark160, mark221, template427, [
       (EN.Certificate.SharedKeys.v13445, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 222), mark160, mark222, template427, [
       (EN.Certificate.SharedKeys.v13428, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 223), mark160, mark223, template427, [
       (EN.Certificate.SharedKeys.v13451, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 224), mark160, mark224, template427, [
       (EN.Certificate.SharedKeys.v13438, maskMove61)]⟩,
     ⟨(blockIndex 160), (blockIndex 225), mark160, mark225, template427, [
       (EN.Certificate.SharedKeys.v13455, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 226), mark160, mark226, template428, [
       (EN.Certificate.SharedKeys.v12781, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 227), mark160, mark227, template428, [
       (EN.Certificate.SharedKeys.v12786, maskMove63)]⟩,
     ⟨(blockIndex 160), (blockIndex 228), mark160, mark228, template428, [
       (EN.Certificate.SharedKeys.v12771, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 229), mark160, mark229, template428, [
       (EN.Certificate.SharedKeys.v12794, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 230), mark160, mark230, template428, [
       (EN.Certificate.SharedKeys.v12751, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 231), mark160, mark231, template428, [
       (EN.Certificate.SharedKeys.v12757, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 232), mark160, mark232, template428, [
       (EN.Certificate.SharedKeys.v12764, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 233), mark160, mark233, template428, [
       (EN.Certificate.SharedKeys.v12778, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 234), mark160, mark234, template429, [
       (EN.Certificate.SharedKeys.v12909, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 235), mark160, mark235, template429, [
       (EN.Certificate.SharedKeys.v12916, maskMove67)]⟩,
     ⟨(blockIndex 160), (blockIndex 236), mark160, mark236, template429, [
       (EN.Certificate.SharedKeys.v12948, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 237), mark160, mark237, template429, [
       (EN.Certificate.SharedKeys.v12862, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 238), mark160, mark238, template429, [
       (EN.Certificate.SharedKeys.v13018, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 239), mark160, mark239, template429, [
       (EN.Certificate.SharedKeys.v13005, maskMove66)]⟩] (by checked_rfl)

end Representatives18624

namespace Representatives18656


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 240), mark160, mark240, template429, [
      (EN.Certificate.SharedKeys.v13012, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 241), mark160, mark241, template429, [
       (EN.Certificate.SharedKeys.v12973, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 242), mark160, mark242, template429, [
       (EN.Certificate.SharedKeys.v12992, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 243), mark160, mark243, template430, [
       (EN.Certificate.SharedKeys.v13499, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 244), mark160, mark244, template430, [
       (EN.Certificate.SharedKeys.v13546, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 245), mark160, mark245, template430, [
       (EN.Certificate.SharedKeys.v13579, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 246), mark160, mark246, template430, [
       (EN.Certificate.SharedKeys.v13607, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 247), mark160, mark247, template430, [
       (EN.Certificate.SharedKeys.v13600, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 248), mark160, mark248, template430, [
       (EN.Certificate.SharedKeys.v13506, maskMove69)]⟩,
     ⟨(blockIndex 160), (blockIndex 249), mark160, mark249, template430, [
       (EN.Certificate.SharedKeys.v13612, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 250), mark160, mark250, template430, [
       (EN.Certificate.SharedKeys.v13553, maskMove69)]⟩,
     ⟨(blockIndex 160), (blockIndex 251), mark160, mark251, template430, [
       (EN.Certificate.SharedKeys.v13586, maskMove69)]⟩,
     ⟨(blockIndex 160), (blockIndex 252), mark160, mark252, template431, [
       (EN.Certificate.SharedKeys.v13702, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 253), mark160, mark253, template431, [
       (EN.Certificate.SharedKeys.v13749, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 254), mark160, mark254, template431, [
       (EN.Certificate.SharedKeys.v13782, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 255), mark160, mark255, template431, [
       (EN.Certificate.SharedKeys.v13650, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 256), mark160, mark256, template431, [
       (EN.Certificate.SharedKeys.v13810, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 257), mark160, mark257, template431, [
       (EN.Certificate.SharedKeys.v13803, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 258), mark160, mark258, template431, [
       (EN.Certificate.SharedKeys.v13709, maskMove71)]⟩,
     ⟨(blockIndex 160), (blockIndex 259), mark160, mark259, template431, [
       (EN.Certificate.SharedKeys.v13815, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 260), mark160, mark260, template431, [
       (EN.Certificate.SharedKeys.v13756, maskMove71)]⟩,
     ⟨(blockIndex 160), (blockIndex 261), mark160, mark261, template431, [
       (EN.Certificate.SharedKeys.v13789, maskMove71)]⟩,
     ⟨(blockIndex 160), (blockIndex 262), mark160, mark262, template432, [
       (EN.Certificate.SharedKeys.v13560, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 263), mark160, mark263, template432, [
       (EN.Certificate.SharedKeys.v13513, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 264), mark160, mark264, template432, [
       (EN.Certificate.SharedKeys.v13593, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 265), mark160, mark265, template432, [
       (EN.Certificate.SharedKeys.v13612, maskMove73)]⟩,
     ⟨(blockIndex 160), (blockIndex 266), mark160, mark266, template432, [
       (EN.Certificate.SharedKeys.v13619, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 267), mark160, mark267, template432, [
       (EN.Certificate.SharedKeys.v13612, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 268), mark160, mark268, template432, [
       (EN.Certificate.SharedKeys.v13513, maskMove73)]⟩,
     ⟨(blockIndex 160), (blockIndex 269), mark160, mark269, template432, [
       (EN.Certificate.SharedKeys.v13560, maskMove73)]⟩,
     ⟨(blockIndex 160), (blockIndex 270), mark160, mark270, template432, [
       (EN.Certificate.SharedKeys.v13593, maskMove73)]⟩,
     ⟨(blockIndex 160), (blockIndex 271), mark160, mark271, template433, [
       (EN.Certificate.SharedKeys.v13763, maskMove74)]⟩] (by checked_rfl)

end Representatives18656

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18688


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 272), mark160, mark272, template433, [
      (EN.Certificate.SharedKeys.v13716, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 273), mark160, mark273, template433, [
       (EN.Certificate.SharedKeys.v13796, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 274), mark160, mark274, template433, [
       (EN.Certificate.SharedKeys.v13657, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 275), mark160, mark275, template433, [
       (EN.Certificate.SharedKeys.v13815, maskMove75)]⟩,
     ⟨(blockIndex 160), (blockIndex 276), mark160, mark276, template433, [
       (EN.Certificate.SharedKeys.v13822, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 277), mark160, mark277, template433, [
       (EN.Certificate.SharedKeys.v13815, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 278), mark160, mark278, template433, [
       (EN.Certificate.SharedKeys.v13716, maskMove75)]⟩,
     ⟨(blockIndex 160), (blockIndex 279), mark160, mark279, template433, [
       (EN.Certificate.SharedKeys.v13763, maskMove75)]⟩,
     ⟨(blockIndex 160), (blockIndex 280), mark160, mark280, template433, [
       (EN.Certificate.SharedKeys.v13796, maskMove75)]⟩,
     ⟨(blockIndex 160), (blockIndex 281), mark160, mark281, template434, [
       (EN.Certificate.SharedKeys.v13993, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 282), mark160, mark282, template434, [
       (EN.Certificate.SharedKeys.v14000, maskMove77)]⟩,
     ⟨(blockIndex 160), (blockIndex 283), mark160, mark283, template434, [
       (EN.Certificate.SharedKeys.v14019, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 284), mark160, mark284, template434, [
       (EN.Certificate.SharedKeys.v14032, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 285), mark160, mark285, template434, [
       (EN.Certificate.SharedKeys.v14039, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 286), mark160, mark286, template434, [
       (EN.Certificate.SharedKeys.v13882, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 287), mark160, mark287, template434, [
       (EN.Certificate.SharedKeys.v14046, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 288), mark160, mark288, template434, [
       (EN.Certificate.SharedKeys.v13889, maskMove77)]⟩,
     ⟨(blockIndex 160), (blockIndex 289), mark160, mark289, template434, [
       (EN.Certificate.SharedKeys.v13927, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 290), mark160, mark290, template434, [
       (EN.Certificate.SharedKeys.v13959, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 291), mark160, mark291, template435, [
       (EN.Certificate.SharedKeys.v14269, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 292), mark160, mark292, template435, [
       (EN.Certificate.SharedKeys.v14276, maskMove79)]⟩,
     ⟨(blockIndex 160), (blockIndex 293), mark160, mark293, template435, [
       (EN.Certificate.SharedKeys.v14295, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 294), mark160, mark294, template435, [
       (EN.Certificate.SharedKeys.v14096, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 295), mark160, mark295, template435, [
       (EN.Certificate.SharedKeys.v14308, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 296), mark160, mark296, template435, [
       (EN.Certificate.SharedKeys.v14315, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 297), mark160, mark297, template435, [
       (EN.Certificate.SharedKeys.v14158, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 298), mark160, mark298, template435, [
       (EN.Certificate.SharedKeys.v14322, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 299), mark160, mark299, template435, [
       (EN.Certificate.SharedKeys.v14165, maskMove79)]⟩,
     ⟨(blockIndex 160), (blockIndex 300), mark160, mark300, template435, [
       (EN.Certificate.SharedKeys.v14203, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 301), mark160, mark301, template435, [
       (EN.Certificate.SharedKeys.v14235, maskMove78)]⟩,
     ⟨(blockIndex 161), (blockIndex 161), mark161, mark161, template436, [
       (EN.Certificate.SharedKeys.v17784, maskMove624), (EN.Certificate.SharedKeys.v32045,
       maskMove1406)]⟩,
     ⟨(blockIndex 161), (blockIndex 163), mark161, mark163, template436, [
       (EN.Certificate.SharedKeys.v17785, maskMove624), (EN.Certificate.SharedKeys.v32046,
       maskMove1406)]⟩] (by checked_rfl)

end Representatives18688

namespace Representatives18720


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 164), mark161, mark164, template436, [
      (EN.Certificate.SharedKeys.v17776, maskMove625), (EN.Certificate.SharedKeys.v32047,
      maskMove1407)]⟩,
     ⟨(blockIndex 161), (blockIndex 165), mark161, mark165, template438, [
       (EN.Certificate.SharedKeys.v22700, maskMove626), (EN.Certificate.SharedKeys.v38138,
       maskMove1408)]⟩,
     ⟨(blockIndex 161), (blockIndex 166), mark161, mark166, template438, [
       (EN.Certificate.SharedKeys.v22701, maskMove627), (EN.Certificate.SharedKeys.v38140,
       maskMove1410)]⟩,
     ⟨(blockIndex 161), (blockIndex 167), mark161, mark167, template438, [
       (EN.Certificate.SharedKeys.v22684, maskMove626), (EN.Certificate.SharedKeys.v38142,
       maskMove1411)]⟩,
     ⟨(blockIndex 161), (blockIndex 168), mark161, mark168, template438, [
       (EN.Certificate.SharedKeys.v22704, maskMove626), (EN.Certificate.SharedKeys.v38142,
       maskMove1412)]⟩,
     ⟨(blockIndex 161), (blockIndex 169), mark161, mark169, template438, [
       (EN.Certificate.SharedKeys.v22706, maskMove626), (EN.Certificate.SharedKeys.v38133,
       maskMove1408)]⟩,
     ⟨(blockIndex 161), (blockIndex 170), mark161, mark170, template438, [
       (EN.Certificate.SharedKeys.v22707, maskMove626), (EN.Certificate.SharedKeys.v38143,
       maskMove1408)]⟩,
     ⟨(blockIndex 161), (blockIndex 171), mark161, mark171, template438, [
       (EN.Certificate.SharedKeys.v22708, maskMove626), (EN.Certificate.SharedKeys.v38144,
       maskMove1408)]⟩,
     ⟨(blockIndex 161), (blockIndex 172), mark161, mark172, template438, [
       (EN.Certificate.SharedKeys.v22690, maskMove626), (EN.Certificate.SharedKeys.v38136,
       maskMove1411)]⟩,
     ⟨(blockIndex 161), (blockIndex 173), mark161, mark173, template439, [
       (EN.Certificate.SharedKeys.v19536, maskMove630), (EN.Certificate.SharedKeys.v32175,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 174), mark161, mark174, template439, [
       (EN.Certificate.SharedKeys.v19542, maskMove630), (EN.Certificate.SharedKeys.v32183,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 175), mark161, mark175, template439, [
       (EN.Certificate.SharedKeys.v19510, maskMove630), (EN.Certificate.SharedKeys.v32187,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 176), mark161, mark176, template439, [
       (EN.Certificate.SharedKeys.v19531, maskMove630), (EN.Certificate.SharedKeys.v32158,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 177), mark161, mark177, template439, [
       (EN.Certificate.SharedKeys.v19540, maskMove630), (EN.Certificate.SharedKeys.v32182,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 178), mark161, mark178, template439, [
       (EN.Certificate.SharedKeys.v19541, maskMove630), (EN.Certificate.SharedKeys.v32167,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 179), mark161, mark179, template439, [
       (EN.Certificate.SharedKeys.v19543, maskMove630), (EN.Certificate.SharedKeys.v32184,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 180), mark161, mark180, template439, [
       (EN.Certificate.SharedKeys.v19518, maskMove630), (EN.Certificate.SharedKeys.v32185,
       maskMove1418)]⟩,
     ⟨(blockIndex 161), (blockIndex 181), mark161, mark181, template440, [
       (EN.Certificate.SharedKeys.v26754, maskMove632), (EN.Certificate.SharedKeys.v38163,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 182), mark161, mark182, template440, [
       (EN.Certificate.SharedKeys.v26764, maskMove632), (EN.Certificate.SharedKeys.v38171,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 183), mark161, mark183, template440, [
       (EN.Certificate.SharedKeys.v26724, maskMove632), (EN.Certificate.SharedKeys.v38174,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 184), mark161, mark184, template440, [
       (EN.Certificate.SharedKeys.v26766, maskMove632), (EN.Certificate.SharedKeys.v38167,
       maskMove1422)]⟩,
     ⟨(blockIndex 161), (blockIndex 185), mark161, mark185, template440, [
       (EN.Certificate.SharedKeys.v26748, maskMove632), (EN.Certificate.SharedKeys.v38149,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 186), mark161, mark186, template440, [
       (EN.Certificate.SharedKeys.v26763, maskMove632), (EN.Certificate.SharedKeys.v38170,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 187), mark161, mark187, template440, [
       (EN.Certificate.SharedKeys.v26759, maskMove632), (EN.Certificate.SharedKeys.v38159,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 188), mark161, mark188, template440, [
       (EN.Certificate.SharedKeys.v26765, maskMove632), (EN.Certificate.SharedKeys.v38172,
       maskMove1421)]⟩,
     ⟨(blockIndex 161), (blockIndex 189), mark161, mark189, template440, [
       (EN.Certificate.SharedKeys.v26733, maskMove632), (EN.Certificate.SharedKeys.v38154,
       maskMove1422)]⟩,
     ⟨(blockIndex 161), (blockIndex 190), mark161, mark190, template441, [
       (EN.Certificate.SharedKeys.v19548, maskMove639), (EN.Certificate.SharedKeys.v32190,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 191), mark161, mark191, template441, [
       (EN.Certificate.SharedKeys.v19539, maskMove639), (EN.Certificate.SharedKeys.v32177,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 192), mark161, mark192, template441, [
       (EN.Certificate.SharedKeys.v19513, maskMove639), (EN.Certificate.SharedKeys.v32198,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 193), mark161, mark193, template441, [
       (EN.Certificate.SharedKeys.v19534, maskMove639), (EN.Certificate.SharedKeys.v32160,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 194), mark161, mark194, template441, [
       (EN.Certificate.SharedKeys.v19549, maskMove639), (EN.Certificate.SharedKeys.v32195,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 195), mark161, mark195, template441, [
       (EN.Certificate.SharedKeys.v19543, maskMove639), (EN.Certificate.SharedKeys.v32184,
       maskMove1430)]⟩] (by checked_rfl)

end Representatives18720

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18752


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 196), mark161, mark196, template441, [
      (EN.Certificate.SharedKeys.v19546, maskMove639), (EN.Certificate.SharedKeys.v32169,
      maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 197), mark161, mark197, template441, [
       (EN.Certificate.SharedKeys.v19521, maskMove639), (EN.Certificate.SharedKeys.v32196,
       maskMove1430)]⟩,
     ⟨(blockIndex 161), (blockIndex 198), mark161, mark198, template442, [
       (EN.Certificate.SharedKeys.v26768, maskMove641), (EN.Certificate.SharedKeys.v38177,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 199), mark161, mark199, template442, [
       (EN.Certificate.SharedKeys.v26756, maskMove641), (EN.Certificate.SharedKeys.v38165,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 200), mark161, mark200, template442, [
       (EN.Certificate.SharedKeys.v26726, maskMove641), (EN.Certificate.SharedKeys.v38179,
       maskMove1433)]⟩,
     ⟨(blockIndex 161), (blockIndex 201), mark161, mark201, template442, [
       (EN.Certificate.SharedKeys.v26771, maskMove641), (EN.Certificate.SharedKeys.v38169,
       maskMove1433)]⟩,
     ⟨(blockIndex 161), (blockIndex 202), mark161, mark202, template442, [
       (EN.Certificate.SharedKeys.v26750, maskMove641), (EN.Certificate.SharedKeys.v38151,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 203), mark161, mark203, template442, [
       (EN.Certificate.SharedKeys.v26770, maskMove641), (EN.Certificate.SharedKeys.v38180,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 204), mark161, mark204, template442, [
       (EN.Certificate.SharedKeys.v26765, maskMove641), (EN.Certificate.SharedKeys.v38172,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 205), mark161, mark205, template442, [
       (EN.Certificate.SharedKeys.v26761, maskMove641), (EN.Certificate.SharedKeys.v38161,
       maskMove1432)]⟩,
     ⟨(blockIndex 161), (blockIndex 206), mark161, mark206, template442, [
       (EN.Certificate.SharedKeys.v26735, maskMove641), (EN.Certificate.SharedKeys.v38156,
       maskMove1433)]⟩,
     ⟨(blockIndex 161), (blockIndex 207), mark161, mark207, template443, [
       (EN.Certificate.SharedKeys.v20947, maskMove648), (EN.Certificate.SharedKeys.v33138,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 208), mark161, mark208, template443, [
       (EN.Certificate.SharedKeys.v20950, maskMove649), (EN.Certificate.SharedKeys.v33140,
       maskMove1441)]⟩,
     ⟨(blockIndex 161), (blockIndex 209), mark161, mark209, template443, [
       (EN.Certificate.SharedKeys.v20937, maskMove648), (EN.Certificate.SharedKeys.v33149,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 210), mark161, mark210, template443, [
       (EN.Certificate.SharedKeys.v20944, maskMove648), (EN.Certificate.SharedKeys.v33122,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 211), mark161, mark211, template443, [
       (EN.Certificate.SharedKeys.v20951, maskMove648), (EN.Certificate.SharedKeys.v33145,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 212), mark161, mark212, template443, [
       (EN.Certificate.SharedKeys.v20947, maskMove650), (EN.Certificate.SharedKeys.v33129,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 213), mark161, mark213, template443, [
       (EN.Certificate.SharedKeys.v20952, maskMove648), (EN.Certificate.SharedKeys.v33146,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 214), mark161, mark214, template443, [
       (EN.Certificate.SharedKeys.v20950, maskMove651), (EN.Certificate.SharedKeys.v33132,
       maskMove1441)]⟩,
     ⟨(blockIndex 161), (blockIndex 215), mark161, mark215, template443, [
       (EN.Certificate.SharedKeys.v20937, maskMove650), (EN.Certificate.SharedKeys.v33147,
       maskMove1440)]⟩,
     ⟨(blockIndex 161), (blockIndex 216), mark161, mark216, template444, [
       (EN.Certificate.SharedKeys.v30767, maskMove654), (EN.Certificate.SharedKeys.v38228,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 217), mark161, mark217, template444, [
       (EN.Certificate.SharedKeys.v30770, maskMove655), (EN.Certificate.SharedKeys.v38230,
       maskMove1449)]⟩,
     ⟨(blockIndex 161), (blockIndex 218), mark161, mark218, template444, [
       (EN.Certificate.SharedKeys.v30754, maskMove654), (EN.Certificate.SharedKeys.v38219,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 219), mark161, mark219, template444, [
       (EN.Certificate.SharedKeys.v30774, maskMove654), (EN.Certificate.SharedKeys.v38208,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 220), mark161, mark220, template444, [
       (EN.Certificate.SharedKeys.v30763, maskMove654), (EN.Certificate.SharedKeys.v38226,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 221), mark161, mark221, template444, [
       (EN.Certificate.SharedKeys.v30772, maskMove654), (EN.Certificate.SharedKeys.v38231,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 222), mark161, mark222, template444, [
       (EN.Certificate.SharedKeys.v30767, maskMove656), (EN.Certificate.SharedKeys.v38199,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 223), mark161, mark223, template444, [
       (EN.Certificate.SharedKeys.v30773, maskMove654), (EN.Certificate.SharedKeys.v38232,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 224), mark161, mark224, template444, [
       (EN.Certificate.SharedKeys.v30770, maskMove657), (EN.Certificate.SharedKeys.v38201,
       maskMove1449)]⟩,
     ⟨(blockIndex 161), (blockIndex 225), mark161, mark225, template444, [
       (EN.Certificate.SharedKeys.v30754, maskMove656), (EN.Certificate.SharedKeys.v38190,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 226), mark161, mark226, template445, [
       (EN.Certificate.SharedKeys.v22907, maskMove679), (EN.Certificate.SharedKeys.v38253,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 227), mark161, mark227, template445, [
       (EN.Certificate.SharedKeys.v22908, maskMove679), (EN.Certificate.SharedKeys.v38255,
       maskMove1476)]⟩] (by checked_rfl)

end Representatives18752

namespace Representatives18784


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 228), mark161, mark228, template445, [
      (EN.Certificate.SharedKeys.v22888, maskMove679), (EN.Certificate.SharedKeys.v38243,
      maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 229), mark161, mark229, template445, [
       (EN.Certificate.SharedKeys.v22906, maskMove679), (EN.Certificate.SharedKeys.v38251,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 230), mark161, mark230, template445, [
       (EN.Certificate.SharedKeys.v22903, maskMove679), (EN.Certificate.SharedKeys.v38252,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 231), mark161, mark231, template445, [
       (EN.Certificate.SharedKeys.v22904, maskMove679), (EN.Certificate.SharedKeys.v38254,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 232), mark161, mark232, template445, [
       (EN.Certificate.SharedKeys.v22905, maskMove679), (EN.Certificate.SharedKeys.v38244,
       maskMove1475)]⟩,
     ⟨(blockIndex 161), (blockIndex 233), mark161, mark233, template445, [
       (EN.Certificate.SharedKeys.v22894, maskMove679), (EN.Certificate.SharedKeys.v38237,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 234), mark161, mark234, template446, [
       (EN.Certificate.SharedKeys.v30441, maskMove683), (EN.Certificate.SharedKeys.v38489,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 235), mark161, mark235, template446, [
       (EN.Certificate.SharedKeys.v30442, maskMove684), (EN.Certificate.SharedKeys.v38491,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 236), mark161, mark236, template446, [
       (EN.Certificate.SharedKeys.v30422, maskMove683), (EN.Certificate.SharedKeys.v38480,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 237), mark161, mark237, template446, [
       (EN.Certificate.SharedKeys.v30446, maskMove683), (EN.Certificate.SharedKeys.v38462,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 238), mark161, mark238, template446, [
       (EN.Certificate.SharedKeys.v30452, maskMove683), (EN.Certificate.SharedKeys.v38487,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 239), mark161, mark239, template446, [
       (EN.Certificate.SharedKeys.v30449, maskMove683), (EN.Certificate.SharedKeys.v38492,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 240), mark161, mark240, template446, [
       (EN.Certificate.SharedKeys.v30450, maskMove683), (EN.Certificate.SharedKeys.v38493,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 241), mark161, mark241, template446, [
       (EN.Certificate.SharedKeys.v30451, maskMove683), (EN.Certificate.SharedKeys.v38469,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 242), mark161, mark242, template446, [
       (EN.Certificate.SharedKeys.v30429, maskMove683), (EN.Certificate.SharedKeys.v38454,
       maskMove1483)]⟩,
     ⟨(blockIndex 161), (blockIndex 243), mark161, mark243, template447, [
       (EN.Certificate.SharedKeys.v27000, maskMove692), (EN.Certificate.SharedKeys.v38344,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 244), mark161, mark244, template447, [
       (EN.Certificate.SharedKeys.v27004, maskMove692), (EN.Certificate.SharedKeys.v38348,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 245), mark161, mark245, template447, [
       (EN.Certificate.SharedKeys.v26986, maskMove692), (EN.Certificate.SharedKeys.v38329,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 246), mark161, mark246, template447, [
       (EN.Certificate.SharedKeys.v26999, maskMove693), (EN.Certificate.SharedKeys.v38340,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 247), mark161, mark247, template447, [
       (EN.Certificate.SharedKeys.v26998, maskMove692), (EN.Certificate.SharedKeys.v38347,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 248), mark161, mark248, template447, [
       (EN.Certificate.SharedKeys.v27001, maskMove692), (EN.Certificate.SharedKeys.v38305,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 249), mark161, mark249, template447, [
       (EN.Certificate.SharedKeys.v27002, maskMove692), (EN.Certificate.SharedKeys.v38349,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 250), mark161, mark250, template447, [
       (EN.Certificate.SharedKeys.v27003, maskMove692), (EN.Certificate.SharedKeys.v38314,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 251), mark161, mark251, template447, [
       (EN.Certificate.SharedKeys.v26987, maskMove693), (EN.Certificate.SharedKeys.v38295,
       maskMove1495)]⟩,
     ⟨(blockIndex 161), (blockIndex 252), mark161, mark252, template448, [
       (EN.Certificate.SharedKeys.v36797, maskMove695), (EN.Certificate.SharedKeys.v38601,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 253), mark161, mark253, template448, [
       (EN.Certificate.SharedKeys.v36807, maskMove695), (EN.Certificate.SharedKeys.v38605,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 254), mark161, mark254, template448, [
       (EN.Certificate.SharedKeys.v36783, maskMove695), (EN.Certificate.SharedKeys.v38586,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 255), mark161, mark255, template448, [
       (EN.Certificate.SharedKeys.v36806, maskMove695), (EN.Certificate.SharedKeys.v38562,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 256), mark161, mark256, template448, [
       (EN.Certificate.SharedKeys.v36805, maskMove695), (EN.Certificate.SharedKeys.v38597,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 257), mark161, mark257, template448, [
       (EN.Certificate.SharedKeys.v36804, maskMove695), (EN.Certificate.SharedKeys.v38604,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 258), mark161, mark258, template448, [
       (EN.Certificate.SharedKeys.v36799, maskMove696), (EN.Certificate.SharedKeys.v38552,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 259), mark161, mark259, template448, [
       (EN.Certificate.SharedKeys.v36809, maskMove695), (EN.Certificate.SharedKeys.v38606,
       maskMove1499)]⟩] (by checked_rfl)

end Representatives18784

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18816


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 260), mark161, mark260, template448, [
      (EN.Certificate.SharedKeys.v36808, maskMove695), (EN.Certificate.SharedKeys.v38571,
      maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 261), mark161, mark261, template448, [
       (EN.Certificate.SharedKeys.v36785, maskMove696), (EN.Certificate.SharedKeys.v38541,
       maskMove1499)]⟩,
     ⟨(blockIndex 161), (blockIndex 262), mark161, mark262, template449, [
       (EN.Certificate.SharedKeys.v27011, maskMove729), (EN.Certificate.SharedKeys.v38351,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 263), mark161, mark263, template449, [
       (EN.Certificate.SharedKeys.v27007, maskMove728), (EN.Certificate.SharedKeys.v38346,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 264), mark161, mark264, template449, [
       (EN.Certificate.SharedKeys.v26990, maskMove728), (EN.Certificate.SharedKeys.v38331,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 265), mark161, mark265, template449, [
       (EN.Certificate.SharedKeys.v27002, maskMove729), (EN.Certificate.SharedKeys.v38342,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 266), mark161, mark266, template449, [
       (EN.Certificate.SharedKeys.v27010, maskMove729), (EN.Certificate.SharedKeys.v38352,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 267), mark161, mark267, template449, [
       (EN.Certificate.SharedKeys.v27002, maskMove728), (EN.Certificate.SharedKeys.v38349,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 268), mark161, mark268, template449, [
       (EN.Certificate.SharedKeys.v27007, maskMove729), (EN.Certificate.SharedKeys.v38307,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 269), mark161, mark269, template449, [
       (EN.Certificate.SharedKeys.v27011, maskMove728), (EN.Certificate.SharedKeys.v38316,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 270), mark161, mark270, template449, [
       (EN.Certificate.SharedKeys.v26990, maskMove729), (EN.Certificate.SharedKeys.v38297,
       maskMove1527)]⟩,
     ⟨(blockIndex 161), (blockIndex 271), mark161, mark271, template450, [
       (EN.Certificate.SharedKeys.v36815, maskMove731), (EN.Certificate.SharedKeys.v38608,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 272), mark161, mark272, template450, [
       (EN.Certificate.SharedKeys.v36803, maskMove731), (EN.Certificate.SharedKeys.v38603,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 273), mark161, mark273, template450, [
       (EN.Certificate.SharedKeys.v36789, maskMove731), (EN.Certificate.SharedKeys.v38588,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 274), mark161, mark274, template450, [
       (EN.Certificate.SharedKeys.v36812, maskMove731), (EN.Certificate.SharedKeys.v38564,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 275), mark161, mark275, template450, [
       (EN.Certificate.SharedKeys.v36809, maskMove732), (EN.Certificate.SharedKeys.v38599,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 276), mark161, mark276, template450, [
       (EN.Certificate.SharedKeys.v36816, maskMove731), (EN.Certificate.SharedKeys.v38609,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 277), mark161, mark277, template450, [
       (EN.Certificate.SharedKeys.v36809, maskMove731), (EN.Certificate.SharedKeys.v38606,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 278), mark161, mark278, template450, [
       (EN.Certificate.SharedKeys.v36803, maskMove732), (EN.Certificate.SharedKeys.v38554,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 279), mark161, mark279, template450, [
       (EN.Certificate.SharedKeys.v36815, maskMove732), (EN.Certificate.SharedKeys.v38573,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 280), mark161, mark280, template450, [
       (EN.Certificate.SharedKeys.v36789, maskMove732), (EN.Certificate.SharedKeys.v38543,
       maskMove1530)]⟩,
     ⟨(blockIndex 161), (blockIndex 281), mark161, mark281, template451, [
       (EN.Certificate.SharedKeys.v31009, maskMove740), (EN.Certificate.SharedKeys.v38441,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 282), mark161, mark282, template451, [
       (EN.Certificate.SharedKeys.v31011, maskMove740), (EN.Certificate.SharedKeys.v38443,
       maskMove1539)]⟩,
     ⟨(blockIndex 161), (blockIndex 283), mark161, mark283, template451, [
       (EN.Certificate.SharedKeys.v30987, maskMove740), (EN.Certificate.SharedKeys.v38432,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 284), mark161, mark284, template451, [
       (EN.Certificate.SharedKeys.v30998, maskMove740), (EN.Certificate.SharedKeys.v38439,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 285), mark161, mark285, template451, [
       (EN.Certificate.SharedKeys.v31008, maskMove740), (EN.Certificate.SharedKeys.v38444,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 286), mark161, mark286, template451, [
       (EN.Certificate.SharedKeys.v31002, maskMove740), (EN.Certificate.SharedKeys.v38412,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 287), mark161, mark287, template451, [
       (EN.Certificate.SharedKeys.v31010, maskMove740), (EN.Certificate.SharedKeys.v38445,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 288), mark161, mark288, template451, [
       (EN.Certificate.SharedKeys.v31005, maskMove741), (EN.Certificate.SharedKeys.v38414,
       maskMove1539)]⟩,
     ⟨(blockIndex 161), (blockIndex 289), mark161, mark289, template451, [
       (EN.Certificate.SharedKeys.v31012, maskMove740), (EN.Certificate.SharedKeys.v38421,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 290), mark161, mark290, template451, [
       (EN.Certificate.SharedKeys.v30980, maskMove740), (EN.Certificate.SharedKeys.v38403,
       maskMove1538)]⟩,
     ⟨(blockIndex 161), (blockIndex 291), mark161, mark291, template452, [
       (EN.Certificate.SharedKeys.v37919, maskMove744), (EN.Certificate.SharedKeys.v38717,
       maskMove1543)]⟩] (by checked_rfl)

end Representatives18816

namespace Representatives18848


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 292), mark161, mark292, template452, [
      (EN.Certificate.SharedKeys.v37921, maskMove745), (EN.Certificate.SharedKeys.v38719,
      maskMove1544)]⟩,
     ⟨(blockIndex 161), (blockIndex 293), mark161, mark293, template452, [
       (EN.Certificate.SharedKeys.v37889, maskMove744), (EN.Certificate.SharedKeys.v38708,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 294), mark161, mark294, template452, [
       (EN.Certificate.SharedKeys.v37910, maskMove744), (EN.Certificate.SharedKeys.v38690,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 295), mark161, mark295, template452, [
       (EN.Certificate.SharedKeys.v37917, maskMove744), (EN.Certificate.SharedKeys.v38715,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 296), mark161, mark296, template452, [
       (EN.Certificate.SharedKeys.v37922, maskMove744), (EN.Certificate.SharedKeys.v38720,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 297), mark161, mark297, template452, [
       (EN.Certificate.SharedKeys.v37903, maskMove744), (EN.Certificate.SharedKeys.v38680,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 298), mark161, mark298, template452, [
       (EN.Certificate.SharedKeys.v37923, maskMove744), (EN.Certificate.SharedKeys.v38721,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 299), mark161, mark299, template452, [
       (EN.Certificate.SharedKeys.v37905, maskMove745), (EN.Certificate.SharedKeys.v38682,
       maskMove1544)]⟩,
     ⟨(blockIndex 161), (blockIndex 300), mark161, mark300, template452, [
       (EN.Certificate.SharedKeys.v37914, maskMove744), (EN.Certificate.SharedKeys.v38697,
       maskMove1543)]⟩,
     ⟨(blockIndex 161), (blockIndex 301), mark161, mark301, template452, [
       (EN.Certificate.SharedKeys.v37881, maskMove744), (EN.Certificate.SharedKeys.v38670,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 164), mark164, mark164, template436, [
       (EN.Certificate.SharedKeys.v17773, maskMove624), (EN.Certificate.SharedKeys.v32051,
       maskMove1406)]⟩,
     ⟨(blockIndex 164), (blockIndex 165), mark164, mark165, template438, [
       (EN.Certificate.SharedKeys.v22692, maskMove626), (EN.Certificate.SharedKeys.v38142,
       maskMove1408)]⟩,
     ⟨(blockIndex 164), (blockIndex 167), mark164, mark167, template438, [
       (EN.Certificate.SharedKeys.v22680, maskMove626), (EN.Certificate.SharedKeys.v38138,
       maskMove1411)]⟩,
     ⟨(blockIndex 164), (blockIndex 168), mark164, mark168, template438, [
       (EN.Certificate.SharedKeys.v22693, maskMove626), (EN.Certificate.SharedKeys.v38140,
       maskMove1412)]⟩,
     ⟨(blockIndex 164), (blockIndex 169), mark164, mark169, template438, [
       (EN.Certificate.SharedKeys.v22694, maskMove626), (EN.Certificate.SharedKeys.v38136,
       maskMove1408)]⟩,
     ⟨(blockIndex 164), (blockIndex 170), mark164, mark170, template438, [
       (EN.Certificate.SharedKeys.v22695, maskMove626), (EN.Certificate.SharedKeys.v38145,
       maskMove1408)]⟩,
     ⟨(blockIndex 164), (blockIndex 172), mark164, mark172, template438, [
       (EN.Certificate.SharedKeys.v22686, maskMove626), (EN.Certificate.SharedKeys.v38133,
       maskMove1411)]⟩,
     ⟨(blockIndex 164), (blockIndex 173), mark164, mark173, template439, [
       (EN.Certificate.SharedKeys.v19524, maskMove630), (EN.Certificate.SharedKeys.v32179,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 174), mark164, mark174, template439, [
       (EN.Certificate.SharedKeys.v19527, maskMove630), (EN.Certificate.SharedKeys.v32192,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 175), mark164, mark175, template439, [
       (EN.Certificate.SharedKeys.v19507, maskMove630), (EN.Certificate.SharedKeys.v32205,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 176), mark164, mark176, template439, [
       (EN.Certificate.SharedKeys.v19523, maskMove630), (EN.Certificate.SharedKeys.v32162,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 177), mark164, mark177, template439, [
       (EN.Certificate.SharedKeys.v19525, maskMove630), (EN.Certificate.SharedKeys.v32186,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 178), mark164, mark178, template439, [
       (EN.Certificate.SharedKeys.v19526, maskMove630), (EN.Certificate.SharedKeys.v32171,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 179), mark164, mark179, template439, [
       (EN.Certificate.SharedKeys.v19528, maskMove630), (EN.Certificate.SharedKeys.v32197,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 180), mark164, mark180, template439, [
       (EN.Certificate.SharedKeys.v19515, maskMove630), (EN.Certificate.SharedKeys.v32201,
       maskMove1418)]⟩,
     ⟨(blockIndex 164), (blockIndex 181), mark164, mark181, template440, [
       (EN.Certificate.SharedKeys.v26739, maskMove632), (EN.Certificate.SharedKeys.v38169,
       maskMove1421)]⟩,
     ⟨(blockIndex 164), (blockIndex 182), mark164, mark182, template440, [
       (EN.Certificate.SharedKeys.v26742, maskMove632), (EN.Certificate.SharedKeys.v38179,
       maskMove1421)]⟩,
     ⟨(blockIndex 164), (blockIndex 183), mark164, mark183, template440, [
       (EN.Certificate.SharedKeys.v26720, maskMove632), (EN.Certificate.SharedKeys.v38177,
       maskMove1422)]⟩,
     ⟨(blockIndex 164), (blockIndex 184), mark164, mark184, template440, [
       (EN.Certificate.SharedKeys.v26744, maskMove632), (EN.Certificate.SharedKeys.v38165,
       maskMove1422)]⟩,
     ⟨(blockIndex 164), (blockIndex 185), mark164, mark185, template440, [
       (EN.Certificate.SharedKeys.v26738, maskMove632), (EN.Certificate.SharedKeys.v38156,
       maskMove1421)]⟩,
     ⟨(blockIndex 164), (blockIndex 186), mark164, mark186, template440, [
       (EN.Certificate.SharedKeys.v26741, maskMove632), (EN.Certificate.SharedKeys.v38175,
       maskMove1421)]⟩,
     ⟨(blockIndex 164), (blockIndex 187), mark164, mark187, template440, [
       (EN.Certificate.SharedKeys.v26740, maskMove632), (EN.Certificate.SharedKeys.v38161,
       maskMove1422)]⟩] (by checked_rfl)

end Representatives18848

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18880


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 188), mark164, mark188, template440, [
      (EN.Certificate.SharedKeys.v26743, maskMove632), (EN.Certificate.SharedKeys.v38181,
      maskMove1422)]⟩,
     ⟨(blockIndex 164), (blockIndex 189), mark164, mark189, template440, [
       (EN.Certificate.SharedKeys.v26729, maskMove632), (EN.Certificate.SharedKeys.v38151,
       maskMove1422)]⟩,
     ⟨(blockIndex 164), (blockIndex 207), mark164, mark207, template443, [
       (EN.Certificate.SharedKeys.v20940, maskMove648), (EN.Certificate.SharedKeys.v33142,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 209), mark164, mark209, template443, [
       (EN.Certificate.SharedKeys.v20933, maskMove648), (EN.Certificate.SharedKeys.v33156,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 210), mark164, mark210, template443, [
       (EN.Certificate.SharedKeys.v20939, maskMove648), (EN.Certificate.SharedKeys.v33124,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 211), mark164, mark211, template443, [
       (EN.Certificate.SharedKeys.v20941, maskMove648), (EN.Certificate.SharedKeys.v33148,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 212), mark164, mark212, template443, [
       (EN.Certificate.SharedKeys.v20940, maskMove650), (EN.Certificate.SharedKeys.v33134,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 215), mark164, mark215, template443, [
       (EN.Certificate.SharedKeys.v20933, maskMove650), (EN.Certificate.SharedKeys.v33152,
       maskMove1440)]⟩,
     ⟨(blockIndex 164), (blockIndex 216), mark164, mark216, template444, [
       (EN.Certificate.SharedKeys.v30758, maskMove654), (EN.Certificate.SharedKeys.v38222,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 218), mark164, mark218, template444, [
       (EN.Certificate.SharedKeys.v30750, maskMove654), (EN.Certificate.SharedKeys.v38216,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 219), mark164, mark219, template444, [
       (EN.Certificate.SharedKeys.v30760, maskMove654), (EN.Certificate.SharedKeys.v38205,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 220), mark164, mark220, template444, [
       (EN.Certificate.SharedKeys.v30757, maskMove654), (EN.Certificate.SharedKeys.v38221,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 221), mark164, mark221, template444, [
       (EN.Certificate.SharedKeys.v30759, maskMove654), (EN.Certificate.SharedKeys.v38223,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 222), mark164, mark222, template444, [
       (EN.Certificate.SharedKeys.v30758, maskMove656), (EN.Certificate.SharedKeys.v38196,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 225), mark164, mark225, template444, [
       (EN.Certificate.SharedKeys.v30750, maskMove656), (EN.Certificate.SharedKeys.v38187,
       maskMove1448)]⟩,
     ⟨(blockIndex 164), (blockIndex 226), mark164, mark226, template445, [
       (EN.Certificate.SharedKeys.v22902, maskMove679), (EN.Certificate.SharedKeys.v38249,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 228), mark164, mark228, template445, [
       (EN.Certificate.SharedKeys.v22887, maskMove679), (EN.Certificate.SharedKeys.v38239,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 229), mark164, mark229, template445, [
       (EN.Certificate.SharedKeys.v22901, maskMove679), (EN.Certificate.SharedKeys.v38247,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 230), mark164, mark230, template445, [
       (EN.Certificate.SharedKeys.v22899, maskMove679), (EN.Certificate.SharedKeys.v38248,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 232), mark164, mark232, template445, [
       (EN.Certificate.SharedKeys.v22900, maskMove679), (EN.Certificate.SharedKeys.v38241,
       maskMove1475)]⟩,
     ⟨(blockIndex 164), (blockIndex 233), mark164, mark233, template445, [
       (EN.Certificate.SharedKeys.v22893, maskMove679), (EN.Certificate.SharedKeys.v38235,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 234), mark164, mark234, template446, [
       (EN.Certificate.SharedKeys.v30433, maskMove683), (EN.Certificate.SharedKeys.v38483,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 236), mark164, mark236, template446, [
       (EN.Certificate.SharedKeys.v30419, maskMove683), (EN.Certificate.SharedKeys.v38477,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 237), mark164, mark237, template446, [
       (EN.Certificate.SharedKeys.v30434, maskMove683), (EN.Certificate.SharedKeys.v38459,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 238), mark164, mark238, template446, [
       (EN.Certificate.SharedKeys.v30437, maskMove683), (EN.Certificate.SharedKeys.v38482,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 239), mark164, mark239, template446, [
       (EN.Certificate.SharedKeys.v30435, maskMove683), (EN.Certificate.SharedKeys.v38484,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 241), mark164, mark241, template446, [
       (EN.Certificate.SharedKeys.v30436, maskMove683), (EN.Certificate.SharedKeys.v38466,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 242), mark164, mark242, template446, [
       (EN.Certificate.SharedKeys.v30426, maskMove683), (EN.Certificate.SharedKeys.v38451,
       maskMove1483)]⟩,
     ⟨(blockIndex 164), (blockIndex 243), mark164, mark243, template447, [
       (EN.Certificate.SharedKeys.v26995, maskMove692), (EN.Certificate.SharedKeys.v38334,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 244), mark164, mark244, template447, [
       (EN.Certificate.SharedKeys.v26997, maskMove693), (EN.Certificate.SharedKeys.v38336,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 245), mark164, mark245, template447, [
       (EN.Certificate.SharedKeys.v26985, maskMove692), (EN.Certificate.SharedKeys.v38326,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 246), mark164, mark246, template447, [
       (EN.Certificate.SharedKeys.v26994, maskMove693), (EN.Certificate.SharedKeys.v38333,
       maskMove1495)]⟩] (by checked_rfl)

end Representatives18880

namespace Representatives18912


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 247), mark164, mark247, template447, [
      (EN.Certificate.SharedKeys.v26994, maskMove692), (EN.Certificate.SharedKeys.v38335,
      maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 248), mark164, mark248, template447, [
       (EN.Certificate.SharedKeys.v26995, maskMove693), (EN.Certificate.SharedKeys.v38302,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 249), mark164, mark249, template447, [
       (EN.Certificate.SharedKeys.v26996, maskMove693), (EN.Certificate.SharedKeys.v38337,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 250), mark164, mark250, template447, [
       (EN.Certificate.SharedKeys.v26997, maskMove692), (EN.Certificate.SharedKeys.v38311,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 251), mark164, mark251, template447, [
       (EN.Certificate.SharedKeys.v26985, maskMove693), (EN.Certificate.SharedKeys.v38292,
       maskMove1495)]⟩,
     ⟨(blockIndex 164), (blockIndex 252), mark164, mark252, template448, [
       (EN.Certificate.SharedKeys.v36791, maskMove695), (EN.Certificate.SharedKeys.v38591,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 253), mark164, mark253, template448, [
       (EN.Certificate.SharedKeys.v36794, maskMove695), (EN.Certificate.SharedKeys.v38593,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 254), mark164, mark254, template448, [
       (EN.Certificate.SharedKeys.v36781, maskMove695), (EN.Certificate.SharedKeys.v38583,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 255), mark164, mark255, template448, [
       (EN.Certificate.SharedKeys.v36793, maskMove695), (EN.Certificate.SharedKeys.v38559,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 256), mark164, mark256, template448, [
       (EN.Certificate.SharedKeys.v36792, maskMove696), (EN.Certificate.SharedKeys.v38590,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 257), mark164, mark257, template448, [
       (EN.Certificate.SharedKeys.v36792, maskMove695), (EN.Certificate.SharedKeys.v38592,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 258), mark164, mark258, template448, [
       (EN.Certificate.SharedKeys.v36791, maskMove696), (EN.Certificate.SharedKeys.v38549,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 259), mark164, mark259, template448, [
       (EN.Certificate.SharedKeys.v36795, maskMove695), (EN.Certificate.SharedKeys.v38594,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 260), mark164, mark260, template448, [
       (EN.Certificate.SharedKeys.v36794, maskMove696), (EN.Certificate.SharedKeys.v38568,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 261), mark164, mark261, template448, [
       (EN.Certificate.SharedKeys.v36781, maskMove696), (EN.Certificate.SharedKeys.v38538,
       maskMove1499)]⟩,
     ⟨(blockIndex 164), (blockIndex 281), mark164, mark281, template451, [
       (EN.Certificate.SharedKeys.v30994, maskMove740), (EN.Certificate.SharedKeys.v38435,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 283), mark164, mark283, template451, [
       (EN.Certificate.SharedKeys.v30984, maskMove740), (EN.Certificate.SharedKeys.v38429,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 284), mark164, mark284, template451, [
       (EN.Certificate.SharedKeys.v30991, maskMove740), (EN.Certificate.SharedKeys.v38434,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 285), mark164, mark285, template451, [
       (EN.Certificate.SharedKeys.v30993, maskMove740), (EN.Certificate.SharedKeys.v38436,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 286), mark164, mark286, template451, [
       (EN.Certificate.SharedKeys.v30992, maskMove740), (EN.Certificate.SharedKeys.v38409,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 289), mark164, mark289, template451, [
       (EN.Certificate.SharedKeys.v30995, maskMove740), (EN.Certificate.SharedKeys.v38418,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 290), mark164, mark290, template451, [
       (EN.Certificate.SharedKeys.v30977, maskMove740), (EN.Certificate.SharedKeys.v38400,
       maskMove1538)]⟩,
     ⟨(blockIndex 164), (blockIndex 291), mark164, mark291, template452, [
       (EN.Certificate.SharedKeys.v37895, maskMove744), (EN.Certificate.SharedKeys.v38711,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 293), mark164, mark293, template452, [
       (EN.Certificate.SharedKeys.v37883, maskMove744), (EN.Certificate.SharedKeys.v38705,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 294), mark164, mark294, template452, [
       (EN.Certificate.SharedKeys.v37892, maskMove744), (EN.Certificate.SharedKeys.v38687,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 295), mark164, mark295, template452, [
       (EN.Certificate.SharedKeys.v37894, maskMove744), (EN.Certificate.SharedKeys.v38710,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 296), mark164, mark296, template452, [
       (EN.Certificate.SharedKeys.v37896, maskMove744), (EN.Certificate.SharedKeys.v38712,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 297), mark164, mark297, template452, [
       (EN.Certificate.SharedKeys.v37891, maskMove744), (EN.Certificate.SharedKeys.v38677,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 300), mark164, mark300, template452, [
       (EN.Certificate.SharedKeys.v37893, maskMove744), (EN.Certificate.SharedKeys.v38694,
       maskMove1543)]⟩,
     ⟨(blockIndex 164), (blockIndex 301), mark164, mark301, template452, [
       (EN.Certificate.SharedKeys.v37875, maskMove744), (EN.Certificate.SharedKeys.v38667,
       maskMove1543)]⟩,
     ⟨(blockIndex 165), (blockIndex 165), mark165, mark165, template453, [
       (EN.Certificate.SharedKeys.v23553, maskMove628), (EN.Certificate.SharedKeys.v43818,
       maskMove1413)]⟩,
     ⟨(blockIndex 165), (blockIndex 166), mark165, mark166, template453, [
       (EN.Certificate.SharedKeys.v23554, maskMove628), (EN.Certificate.SharedKeys.v43820,
       maskMove1413)]⟩] (by checked_rfl)

end Representatives18912

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
