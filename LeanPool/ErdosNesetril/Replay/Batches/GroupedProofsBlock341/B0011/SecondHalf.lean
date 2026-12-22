/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock341.B0011.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block341.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Replay.Keys.P066

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5824


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 160), mark73, mark160, template211, [
      (EN.Certificate.SharedKeys.v29001, maskMove263), (EN.Certificate.SharedKeys.v37950,
      maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), mark73, mark161, template212, [
       (EN.Certificate.SharedKeys.v30830, maskMove267), (EN.Certificate.SharedKeys.v37982,
       maskMove782)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), mark73, mark163, template212, [
       (EN.Certificate.SharedKeys.v30839, maskMove267), (EN.Certificate.SharedKeys.v37990,
       maskMove782)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), mark73, mark164, template212, [
       (EN.Certificate.SharedKeys.v30845, maskMove267), (EN.Certificate.SharedKeys.v37994,
       maskMove782)]⟩,
     ⟨(blockIndex 73), (blockIndex 165), mark73, mark165, template212, [
       (EN.Certificate.SharedKeys.v30839, maskMove268), (EN.Certificate.SharedKeys.v37982,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 166), mark73, mark166, template212, [
       (EN.Certificate.SharedKeys.v30846, maskMove267), (EN.Certificate.SharedKeys.v37995,
       maskMove782)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), mark73, mark167, template212, [
       (EN.Certificate.SharedKeys.v30847, maskMove267), (EN.Certificate.SharedKeys.v37996,
       maskMove782)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), mark73, mark168, template212, [
       (EN.Certificate.SharedKeys.v30847, maskMove268), (EN.Certificate.SharedKeys.v37995,
       maskMove783)]⟩,
     ⟨(blockIndex 73), (blockIndex 171), mark73, mark171, template212, [
       (EN.Certificate.SharedKeys.v30849, maskMove267), (EN.Certificate.SharedKeys.v37996,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), mark73, mark172, template213, [
       (EN.Certificate.SharedKeys.v08929, maskMove29)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), mark73, mark173, template214, [
       (EN.Certificate.SharedKeys.v28114, maskMove312), (EN.Certificate.SharedKeys.v38356,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), mark73, mark176, template213, [
       (EN.Certificate.SharedKeys.v08977, maskMove29)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), mark73, mark177, template214, [
       (EN.Certificate.SharedKeys.v28131, maskMove312), (EN.Certificate.SharedKeys.v38365,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), mark73, mark178, template213, [
       (EN.Certificate.SharedKeys.v09003, maskMove29)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), mark73, mark179, template214, [
       (EN.Certificate.SharedKeys.v28129, maskMove312), (EN.Certificate.SharedKeys.v38371,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), mark73, mark180, template213, [
       (EN.Certificate.SharedKeys.v09009, maskMove29)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), mark73, mark181, template214, [
       (EN.Certificate.SharedKeys.v28105, maskMove312), (EN.Certificate.SharedKeys.v38374,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), mark73, mark182, template213, [
       (EN.Certificate.SharedKeys.v09015, maskMove29)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), mark73, mark183, template214, [
       (EN.Certificate.SharedKeys.v28121, maskMove312), (EN.Certificate.SharedKeys.v38376,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), mark73, mark186, template214, [
       (EN.Certificate.SharedKeys.v28130, maskMove312), (EN.Certificate.SharedKeys.v38373,
       maskMove847)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), mark73, mark187, template215, [
       (EN.Certificate.SharedKeys.v32565, maskMove318), (EN.Certificate.SharedKeys.v38407,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), mark73, mark189, template215, [
       (EN.Certificate.SharedKeys.v32582, maskMove318), (EN.Certificate.SharedKeys.v38416,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), mark73, mark190, template215, [
       (EN.Certificate.SharedKeys.v32580, maskMove318), (EN.Certificate.SharedKeys.v38422,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 191), mark73, mark191, template215, [
       (EN.Certificate.SharedKeys.v32581, maskMove318), (EN.Certificate.SharedKeys.v38398,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), mark73, mark192, template215, [
       (EN.Certificate.SharedKeys.v32556, maskMove318), (EN.Certificate.SharedKeys.v38425,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), mark73, mark193, template215, [
       (EN.Certificate.SharedKeys.v32572, maskMove318), (EN.Certificate.SharedKeys.v38427,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 195), mark73, mark195, template215, [
       (EN.Certificate.SharedKeys.v32583, maskMove318), (EN.Certificate.SharedKeys.v38424,
       maskMove851)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), mark73, mark196, template216, [
       (EN.Certificate.SharedKeys.v28727, maskMove327), (EN.Certificate.SharedKeys.v38957,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 197), mark73, mark197, template216, [
       (EN.Certificate.SharedKeys.v28757, maskMove327), (EN.Certificate.SharedKeys.v38968,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 198), mark73, mark198, template216, [
       (EN.Certificate.SharedKeys.v28771, maskMove327), (EN.Certificate.SharedKeys.v38978,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), mark73, mark199, template216, [
       (EN.Certificate.SharedKeys.v28769, maskMove327), (EN.Certificate.SharedKeys.v38987,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), mark73, mark200, template216, [
       (EN.Certificate.SharedKeys.v28717, maskMove327), (EN.Certificate.SharedKeys.v38991,
       maskMove855)]⟩] (by checked_rfl)

end Representatives5824

namespace Representatives5856


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 201), mark73, mark201, template216, [
      (EN.Certificate.SharedKeys.v28736, maskMove327), (EN.Certificate.SharedKeys.v38993,
      maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), mark73, mark202, template216, [
       (EN.Certificate.SharedKeys.v28744, maskMove327), (EN.Certificate.SharedKeys.v38988,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), mark73, mark203, template216, [
       (EN.Certificate.SharedKeys.v28762, maskMove327), (EN.Certificate.SharedKeys.v38995,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), mark73, mark204, template216, [
       (EN.Certificate.SharedKeys.v28770, maskMove327), (EN.Certificate.SharedKeys.v38990,
       maskMove855)]⟩,
     ⟨(blockIndex 73), (blockIndex 205), mark73, mark205, template217, [
       (EN.Certificate.SharedKeys.v32794, maskMove332), (EN.Certificate.SharedKeys.v39048,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), mark73, mark206, template217, [
       (EN.Certificate.SharedKeys.v32828, maskMove332), (EN.Certificate.SharedKeys.v39059,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), mark73, mark207, template217, [
       (EN.Certificate.SharedKeys.v32847, maskMove332), (EN.Certificate.SharedKeys.v39069,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), mark73, mark208, template217, [
       (EN.Certificate.SharedKeys.v32846, maskMove332), (EN.Certificate.SharedKeys.v39078,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), mark73, mark209, template217, [
       (EN.Certificate.SharedKeys.v32843, maskMove332), (EN.Certificate.SharedKeys.v39036,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), mark73, mark210, template217, [
       (EN.Certificate.SharedKeys.v32783, maskMove332), (EN.Certificate.SharedKeys.v39082,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), mark73, mark211, template217, [
       (EN.Certificate.SharedKeys.v32813, maskMove332), (EN.Certificate.SharedKeys.v39084,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), mark73, mark212, template217, [
       (EN.Certificate.SharedKeys.v32804, maskMove332), (EN.Certificate.SharedKeys.v39079,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), mark73, mark213, template217, [
       (EN.Certificate.SharedKeys.v32834, maskMove332), (EN.Certificate.SharedKeys.v39086,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), mark73, mark214, template217, [
       (EN.Certificate.SharedKeys.v32848, maskMove332), (EN.Certificate.SharedKeys.v39081,
       maskMove857)]⟩,
     ⟨(blockIndex 73), (blockIndex 234), mark73, mark234, template220, [
       (EN.Certificate.SharedKeys.v29958, maskMove356), (EN.Certificate.SharedKeys.v39827,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 236), mark73, mark236, template220, [
       (EN.Certificate.SharedKeys.v29983, maskMove356), (EN.Certificate.SharedKeys.v39838,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 237), mark73, mark237, template220, [
       (EN.Certificate.SharedKeys.v29982, maskMove356), (EN.Certificate.SharedKeys.v39844,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 238), mark73, mark238, template220, [
       (EN.Certificate.SharedKeys.v29947, maskMove356), (EN.Certificate.SharedKeys.v39846,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 239), mark73, mark239, template220, [
       (EN.Certificate.SharedKeys.v29974, maskMove356), (EN.Certificate.SharedKeys.v39848,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 240), mark73, mark240, template220, [
       (EN.Certificate.SharedKeys.v29967, maskMove356), (EN.Certificate.SharedKeys.v39831,
       maskMove881)]⟩,
     ⟨(blockIndex 73), (blockIndex 243), mark73, mark243, template220, [
       (EN.Certificate.SharedKeys.v29984, maskMove356), (EN.Certificate.SharedKeys.v39845,
       maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 244), mark73, mark244, template221, [
       (EN.Certificate.SharedKeys.v33895, maskMove362), (EN.Certificate.SharedKeys.v39864,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), mark73, mark246, template221, [
       (EN.Certificate.SharedKeys.v33927, maskMove362), (EN.Certificate.SharedKeys.v39875,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 247), mark73, mark247, template221, [
       (EN.Certificate.SharedKeys.v33926, maskMove362), (EN.Certificate.SharedKeys.v39881,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 248), mark73, mark248, template221, [
       (EN.Certificate.SharedKeys.v33923, maskMove362), (EN.Certificate.SharedKeys.v39858,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), mark73, mark249, template221, [
       (EN.Certificate.SharedKeys.v33883, maskMove362), (EN.Certificate.SharedKeys.v39883,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 250), mark73, mark250, template221, [
       (EN.Certificate.SharedKeys.v33913, maskMove362), (EN.Certificate.SharedKeys.v39885,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), mark73, mark251, template221, [
       (EN.Certificate.SharedKeys.v33905, maskMove362), (EN.Certificate.SharedKeys.v39868,
       maskMove887)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), mark73, mark254, template221, [
       (EN.Certificate.SharedKeys.v33928, maskMove362), (EN.Certificate.SharedKeys.v39882,
       maskMove885)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), mark73, mark255, template222, [
       (EN.Certificate.SharedKeys.v37022, maskMove442), (EN.Certificate.SharedKeys.v39919,
       maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), mark73, mark257, template222, [
       (EN.Certificate.SharedKeys.v37031, maskMove442), (EN.Certificate.SharedKeys.v39926,
       maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), mark73, mark258, template222, [
       (EN.Certificate.SharedKeys.v37033, maskMove442), (EN.Certificate.SharedKeys.v39930,
       maskMove957)]⟩] (by checked_rfl)

end Representatives5856

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5888


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 259), mark73, mark259, template222, [
      (EN.Certificate.SharedKeys.v37013, maskMove442), (EN.Certificate.SharedKeys.v39931,
      maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), mark73, mark260, template222, [
       (EN.Certificate.SharedKeys.v37023, maskMove444), (EN.Certificate.SharedKeys.v39932,
       maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 262), mark73, mark262, template222, [
       (EN.Certificate.SharedKeys.v37034, maskMove442), (EN.Certificate.SharedKeys.v39897,
       maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 263), mark73, mark263, template222, [
       (EN.Certificate.SharedKeys.v37035, maskMove442), (EN.Certificate.SharedKeys.v39912,
       maskMove957)]⟩,
     ⟨(blockIndex 73), (blockIndex 264), mark73, mark264, template223, [
       (EN.Certificate.SharedKeys.v38194, maskMove448), (EN.Certificate.SharedKeys.v39980,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 266), mark73, mark266, template223, [
       (EN.Certificate.SharedKeys.v38203, maskMove448), (EN.Certificate.SharedKeys.v39987,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 267), mark73, mark267, template223, [
       (EN.Certificate.SharedKeys.v38209, maskMove448), (EN.Certificate.SharedKeys.v39991,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 268), mark73, mark268, template223, [
       (EN.Certificate.SharedKeys.v38185, maskMove448), (EN.Certificate.SharedKeys.v39949,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 269), mark73, mark269, template223, [
       (EN.Certificate.SharedKeys.v38212, maskMove448), (EN.Certificate.SharedKeys.v39992,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 270), mark73, mark270, template223, [
       (EN.Certificate.SharedKeys.v38213, maskMove448), (EN.Certificate.SharedKeys.v39993,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 272), mark73, mark272, template223, [
       (EN.Certificate.SharedKeys.v38210, maskMove448), (EN.Certificate.SharedKeys.v39958,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 273), mark73, mark273, template223, [
       (EN.Certificate.SharedKeys.v38211, maskMove448), (EN.Certificate.SharedKeys.v39973,
       maskMove963)]⟩,
     ⟨(blockIndex 73), (blockIndex 274), mark73, mark274, template224, [
       (EN.Certificate.SharedKeys.v37147, maskMove452), (EN.Certificate.SharedKeys.v40053,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 275), mark73, mark275, template224, [
       (EN.Certificate.SharedKeys.v37181, maskMove452), (EN.Certificate.SharedKeys.v40061,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 276), mark73, mark276, template224, [
       (EN.Certificate.SharedKeys.v37196, maskMove452), (EN.Certificate.SharedKeys.v40068,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 277), mark73, mark277, template224, [
       (EN.Certificate.SharedKeys.v37199, maskMove452), (EN.Certificate.SharedKeys.v40074,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 278), mark73, mark278, template224, [
       (EN.Certificate.SharedKeys.v37136, maskMove452), (EN.Certificate.SharedKeys.v40075,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 279), mark73, mark279, template224, [
       (EN.Certificate.SharedKeys.v37166, maskMove452), (EN.Certificate.SharedKeys.v40076,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 280), mark73, mark280, template224, [
       (EN.Certificate.SharedKeys.v37157, maskMove452), (EN.Certificate.SharedKeys.v40011,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 281), mark73, mark281, template224, [
       (EN.Certificate.SharedKeys.v37187, maskMove452), (EN.Certificate.SharedKeys.v40078,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 282), mark73, mark282, template224, [
       (EN.Certificate.SharedKeys.v37200, maskMove452), (EN.Certificate.SharedKeys.v40023,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 283), mark73, mark283, template224, [
       (EN.Certificate.SharedKeys.v37201, maskMove452), (EN.Certificate.SharedKeys.v40044,
       maskMove969)]⟩,
     ⟨(blockIndex 73), (blockIndex 284), mark73, mark284, template225, [
       (EN.Certificate.SharedKeys.v38763, maskMove454), (EN.Certificate.SharedKeys.v40158,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 285), mark73, mark285, template225, [
       (EN.Certificate.SharedKeys.v38768, maskMove454), (EN.Certificate.SharedKeys.v40166,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 286), mark73, mark286, template225, [
       (EN.Certificate.SharedKeys.v38777, maskMove454), (EN.Certificate.SharedKeys.v40173,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 287), mark73, mark287, template225, [
       (EN.Certificate.SharedKeys.v38784, maskMove454), (EN.Certificate.SharedKeys.v40179,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 288), mark73, mark288, template225, [
       (EN.Certificate.SharedKeys.v38751, maskMove454), (EN.Certificate.SharedKeys.v40103,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 289), mark73, mark289, template225, [
       (EN.Certificate.SharedKeys.v38757, maskMove455), (EN.Certificate.SharedKeys.v40180,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 290), mark73, mark290, template225, [
       (EN.Certificate.SharedKeys.v38781, maskMove455), (EN.Certificate.SharedKeys.v40181,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 291), mark73, mark291, template225, [
       (EN.Certificate.SharedKeys.v38773, maskMove455), (EN.Certificate.SharedKeys.v40116,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 292), mark73, mark292, template225, [
       (EN.Certificate.SharedKeys.v38788, maskMove454), (EN.Certificate.SharedKeys.v40183,
       maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 293), mark73, mark293, template225, [
       (EN.Certificate.SharedKeys.v38785, maskMove454), (EN.Certificate.SharedKeys.v40128,
       maskMove972)]⟩] (by checked_rfl)

end Representatives5888

namespace Representatives5920


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 294), mark73, mark294, template225, [
      (EN.Certificate.SharedKeys.v38786, maskMove454), (EN.Certificate.SharedKeys.v40149,
      maskMove972)]⟩,
     ⟨(blockIndex 73), (blockIndex 316), mark73, mark316, template228, [
       (EN.Certificate.SharedKeys.v37526, maskMove488), (EN.Certificate.SharedKeys.v40241,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 318), mark73, mark318, template228, [
       (EN.Certificate.SharedKeys.v37540, maskMove488), (EN.Certificate.SharedKeys.v40248,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 319), mark73, mark319, template228, [
       (EN.Certificate.SharedKeys.v37543, maskMove488), (EN.Certificate.SharedKeys.v40252,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 320), mark73, mark320, template228, [
       (EN.Certificate.SharedKeys.v37516, maskMove488), (EN.Certificate.SharedKeys.v40253,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 321), mark73, mark321, template228, [
       (EN.Certificate.SharedKeys.v37534, maskMove488), (EN.Certificate.SharedKeys.v40254,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 322), mark73, mark322, template228, [
       (EN.Certificate.SharedKeys.v37528, maskMove490), (EN.Certificate.SharedKeys.v40208,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 325), mark73, mark325, template228, [
       (EN.Certificate.SharedKeys.v37542, maskMove490), (EN.Certificate.SharedKeys.v40219,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 326), mark73, mark326, template228, [
       (EN.Certificate.SharedKeys.v37544, maskMove488), (EN.Certificate.SharedKeys.v40234,
       maskMove1019)]⟩,
     ⟨(blockIndex 73), (blockIndex 327), mark73, mark327, template229, [
       (EN.Certificate.SharedKeys.v39811, maskMove494), (EN.Certificate.SharedKeys.v40317,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 329), mark73, mark329, template229, [
       (EN.Certificate.SharedKeys.v39816, maskMove494), (EN.Certificate.SharedKeys.v40324,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 330), mark73, mark330, template229, [
       (EN.Certificate.SharedKeys.v39821, maskMove494), (EN.Certificate.SharedKeys.v40328,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 331), mark73, mark331, template229, [
       (EN.Certificate.SharedKeys.v39804, maskMove494), (EN.Certificate.SharedKeys.v40272,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 332), mark73, mark332, template229, [
       (EN.Certificate.SharedKeys.v39807, maskMove496), (EN.Certificate.SharedKeys.v40329,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 333), mark73, mark333, template229, [
       (EN.Certificate.SharedKeys.v39820, maskMove496), (EN.Certificate.SharedKeys.v40330,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 334), mark73, mark334, template229, [
       (EN.Certificate.SharedKeys.v39814, maskMove495), (EN.Certificate.SharedKeys.v40284,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 337), mark73, mark337, template229, [
       (EN.Certificate.SharedKeys.v39818, maskMove495), (EN.Certificate.SharedKeys.v40295,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 338), mark73, mark338, template229, [
       (EN.Certificate.SharedKeys.v39822, maskMove494), (EN.Certificate.SharedKeys.v40310,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template205, [
       (EN.Certificate.SharedKeys.v20385, maskMove182), (EN.Certificate.SharedKeys.v30960,
       maskMove708)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template205, [
       (EN.Certificate.SharedKeys.v20387, maskMove182), (EN.Certificate.SharedKeys.v30962,
       maskMove708)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template205, [
       (EN.Certificate.SharedKeys.v20388, maskMove183), (EN.Certificate.SharedKeys.v30961,
       maskMove709)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), mark74, mark79, template206, [
       (EN.Certificate.SharedKeys.v20999, maskMove184), (EN.Certificate.SharedKeys.v31100,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), mark74, mark81, template206, [
       (EN.Certificate.SharedKeys.v21007, maskMove184), (EN.Certificate.SharedKeys.v31118,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), mark74, mark82, template206, [
       (EN.Certificate.SharedKeys.v21012, maskMove184), (EN.Certificate.SharedKeys.v31124,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), mark74, mark83, template206, [
       (EN.Certificate.SharedKeys.v21007, maskMove185), (EN.Certificate.SharedKeys.v31111,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), mark74, mark84, template206, [
       (EN.Certificate.SharedKeys.v21015, maskMove184), (EN.Certificate.SharedKeys.v31129,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), mark74, mark85, template206, [
       (EN.Certificate.SharedKeys.v21016, maskMove184), (EN.Certificate.SharedKeys.v31132,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), mark74, mark86, template206, [
       (EN.Certificate.SharedKeys.v21016, maskMove185), (EN.Certificate.SharedKeys.v31130,
       maskMove711)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), mark74, mark117, template207, [
       (EN.Certificate.SharedKeys.v26481, maskMove216), (EN.Certificate.SharedKeys.v36842,
       maskMove732)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), mark74, mark118, template207, [
       (EN.Certificate.SharedKeys.v26482, maskMove216), (EN.Certificate.SharedKeys.v36844,
       maskMove732)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), mark74, mark119, template207, [
       (EN.Certificate.SharedKeys.v26483, maskMove216), (EN.Certificate.SharedKeys.v36843,
       maskMove732)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), mark74, mark120, template207, [
       (EN.Certificate.SharedKeys.v26485, maskMove216), (EN.Certificate.SharedKeys.v36846,
       maskMove732)]⟩] (by checked_rfl)

end Representatives5920

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5952


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 121), mark74, mark121, template207, [
      (EN.Certificate.SharedKeys.v26487, maskMove216), (EN.Certificate.SharedKeys.v36848,
      maskMove732)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), mark74, mark122, template208, [
       (EN.Certificate.SharedKeys.v26910, maskMove218), (EN.Certificate.SharedKeys.v36913,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), mark74, mark123, template208, [
       (EN.Certificate.SharedKeys.v26921, maskMove218), (EN.Certificate.SharedKeys.v36922,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), mark74, mark124, template208, [
       (EN.Certificate.SharedKeys.v26931, maskMove218), (EN.Certificate.SharedKeys.v36932,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), mark74, mark125, template208, [
       (EN.Certificate.SharedKeys.v26948, maskMove218), (EN.Certificate.SharedKeys.v36938,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), mark74, mark126, template208, [
       (EN.Certificate.SharedKeys.v26940, maskMove218), (EN.Certificate.SharedKeys.v36923,
       maskMove735)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), mark74, mark127, template208, [
       (EN.Certificate.SharedKeys.v26955, maskMove218), (EN.Certificate.SharedKeys.v36943,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), mark74, mark128, template208, [
       (EN.Certificate.SharedKeys.v26956, maskMove218), (EN.Certificate.SharedKeys.v36945,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), mark74, mark129, template208, [
       (EN.Certificate.SharedKeys.v26957, maskMove218), (EN.Certificate.SharedKeys.v36944,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), mark74, mark130, template208, [
       (EN.Certificate.SharedKeys.v26959, maskMove218), (EN.Certificate.SharedKeys.v36947,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), mark74, mark131, template208, [
       (EN.Certificate.SharedKeys.v26961, maskMove218), (EN.Certificate.SharedKeys.v36949,
       maskMove734)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template211, [
       (EN.Certificate.SharedKeys.v28958, maskMove263), (EN.Certificate.SharedKeys.v37928,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template211, [
       (EN.Certificate.SharedKeys.v28962, maskMove263), (EN.Certificate.SharedKeys.v37939,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template211, [
       (EN.Certificate.SharedKeys.v28963, maskMove263), (EN.Certificate.SharedKeys.v37946,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template211, [
       (EN.Certificate.SharedKeys.v28957, maskMove263), (EN.Certificate.SharedKeys.v37952,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template211, [
       (EN.Certificate.SharedKeys.v28959, maskMove263), (EN.Certificate.SharedKeys.v37954,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template211, [
       (EN.Certificate.SharedKeys.v28960, maskMove263), (EN.Certificate.SharedKeys.v37953,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), mark74, mark160, template211, [
       (EN.Certificate.SharedKeys.v28964, maskMove263), (EN.Certificate.SharedKeys.v37956,
       maskMove776)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), mark74, mark161, template212, [
       (EN.Certificate.SharedKeys.v30831, maskMove267), (EN.Certificate.SharedKeys.v37983,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), mark74, mark163, template212, [
       (EN.Certificate.SharedKeys.v30840, maskMove267), (EN.Certificate.SharedKeys.v37991,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), mark74, mark164, template212, [
       (EN.Certificate.SharedKeys.v30846, maskMove267), (EN.Certificate.SharedKeys.v37995,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), mark74, mark165, template212, [
       (EN.Certificate.SharedKeys.v30840, maskMove268), (EN.Certificate.SharedKeys.v37986,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), mark74, mark166, template212, [
       (EN.Certificate.SharedKeys.v30850, maskMove267), (EN.Certificate.SharedKeys.v37998,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), mark74, mark167, template212, [
       (EN.Certificate.SharedKeys.v30851, maskMove267), (EN.Certificate.SharedKeys.v38000,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), mark74, mark168, template212, [
       (EN.Certificate.SharedKeys.v30851, maskMove268), (EN.Certificate.SharedKeys.v37999,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), mark74, mark171, template212, [
       (EN.Certificate.SharedKeys.v30853, maskMove267), (EN.Certificate.SharedKeys.v38002,
       maskMove782)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), mark74, mark172, template213, [
       (EN.Certificate.SharedKeys.v08936, maskMove29)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), mark74, mark173, template214, [
       (EN.Certificate.SharedKeys.v28102, maskMove312), (EN.Certificate.SharedKeys.v38359,
       maskMove847)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), mark74, mark176, template213, [
       (EN.Certificate.SharedKeys.v08983, maskMove29)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), mark74, mark177, template214, [
       (EN.Certificate.SharedKeys.v28107, maskMove312), (EN.Certificate.SharedKeys.v38368,
       maskMove847)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), mark74, mark178, template213, [
       (EN.Certificate.SharedKeys.v09009, maskMove29)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), mark74, mark179, template214, [
       (EN.Certificate.SharedKeys.v28105, maskMove312), (EN.Certificate.SharedKeys.v38374,
       maskMove847)]⟩] (by checked_rfl)

end Representatives5952

namespace Representatives5984


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 180), mark74, mark180, template213, [
      (EN.Certificate.SharedKeys.v09029, maskMove29)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), mark74, mark181, template214, [
       (EN.Certificate.SharedKeys.v28101, maskMove312), (EN.Certificate.SharedKeys.v38386,
       maskMove847)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), mark74, mark182, template213, [
       (EN.Certificate.SharedKeys.v09035, maskMove29)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), mark74, mark183, template214, [
       (EN.Certificate.SharedKeys.v28103, maskMove312), (EN.Certificate.SharedKeys.v38388,
       maskMove847)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), mark74, mark186, template214, [
       (EN.Certificate.SharedKeys.v28106, maskMove312), (EN.Certificate.SharedKeys.v38383,
       maskMove847)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), mark74, mark187, template215, [
       (EN.Certificate.SharedKeys.v32553, maskMove318), (EN.Certificate.SharedKeys.v38410,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), mark74, mark189, template215, [
       (EN.Certificate.SharedKeys.v32557, maskMove318), (EN.Certificate.SharedKeys.v38419,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), mark74, mark190, template215, [
       (EN.Certificate.SharedKeys.v32556, maskMove318), (EN.Certificate.SharedKeys.v38425,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), mark74, mark191, template215, [
       (EN.Certificate.SharedKeys.v32556, maskMove319), (EN.Certificate.SharedKeys.v38401,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), mark74, mark192, template215, [
       (EN.Certificate.SharedKeys.v32552, maskMove318), (EN.Certificate.SharedKeys.v38437,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), mark74, mark193, template215, [
       (EN.Certificate.SharedKeys.v32554, maskMove318), (EN.Certificate.SharedKeys.v38439,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), mark74, mark195, template215, [
       (EN.Certificate.SharedKeys.v32558, maskMove318), (EN.Certificate.SharedKeys.v38434,
       maskMove851)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), mark74, mark196, template216, [
       (EN.Certificate.SharedKeys.v28710, maskMove327), (EN.Certificate.SharedKeys.v38961,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), mark74, mark197, template216, [
       (EN.Certificate.SharedKeys.v28714, maskMove327), (EN.Certificate.SharedKeys.v38972,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), mark74, mark198, template216, [
       (EN.Certificate.SharedKeys.v28719, maskMove327), (EN.Certificate.SharedKeys.v38982,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), mark74, mark199, template216, [
       (EN.Certificate.SharedKeys.v28717, maskMove327), (EN.Certificate.SharedKeys.v38991,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), mark74, mark200, template216, [
       (EN.Certificate.SharedKeys.v28709, maskMove327), (EN.Certificate.SharedKeys.v39017,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), mark74, mark201, template216, [
       (EN.Certificate.SharedKeys.v28711, maskMove327), (EN.Certificate.SharedKeys.v39019,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), mark74, mark202, template216, [
       (EN.Certificate.SharedKeys.v28712, maskMove327), (EN.Certificate.SharedKeys.v38999,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), mark74, mark203, template216, [
       (EN.Certificate.SharedKeys.v28715, maskMove327), (EN.Certificate.SharedKeys.v39021,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), mark74, mark204, template216, [
       (EN.Certificate.SharedKeys.v28718, maskMove327), (EN.Certificate.SharedKeys.v39012,
       maskMove855)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), mark74, mark205, template217, [
       (EN.Certificate.SharedKeys.v32775, maskMove332), (EN.Certificate.SharedKeys.v39052,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), mark74, mark206, template217, [
       (EN.Certificate.SharedKeys.v32779, maskMove332), (EN.Certificate.SharedKeys.v39063,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), mark74, mark207, template217, [
       (EN.Certificate.SharedKeys.v32784, maskMove332), (EN.Certificate.SharedKeys.v39073,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), mark74, mark208, template217, [
       (EN.Certificate.SharedKeys.v32783, maskMove332), (EN.Certificate.SharedKeys.v39082,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), mark74, mark209, template217, [
       (EN.Certificate.SharedKeys.v32782, maskMove332), (EN.Certificate.SharedKeys.v39040,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), mark74, mark210, template217, [
       (EN.Certificate.SharedKeys.v32774, maskMove332), (EN.Certificate.SharedKeys.v39108,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), mark74, mark211, template217, [
       (EN.Certificate.SharedKeys.v32777, maskMove332), (EN.Certificate.SharedKeys.v39110,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), mark74, mark212, template217, [
       (EN.Certificate.SharedKeys.v32776, maskMove332), (EN.Certificate.SharedKeys.v39090,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), mark74, mark213, template217, [
       (EN.Certificate.SharedKeys.v32780, maskMove332), (EN.Certificate.SharedKeys.v39112,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), mark74, mark214, template217, [
       (EN.Certificate.SharedKeys.v32785, maskMove332), (EN.Certificate.SharedKeys.v39103,
       maskMove857)]⟩,
     ⟨(blockIndex 74), (blockIndex 234), mark74, mark234, template220, [
       (EN.Certificate.SharedKeys.v29943, maskMove356), (EN.Certificate.SharedKeys.v39832,
       maskMove879)]⟩] (by checked_rfl)

end Representatives5984

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6016


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 236), mark74, mark236, template220, [
      (EN.Certificate.SharedKeys.v29948, maskMove356), (EN.Certificate.SharedKeys.v39841,
      maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 237), mark74, mark237, template220, [
       (EN.Certificate.SharedKeys.v29947, maskMove356), (EN.Certificate.SharedKeys.v39846,
       maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 238), mark74, mark238, template220, [
       (EN.Certificate.SharedKeys.v29942, maskMove356), (EN.Certificate.SharedKeys.v39849,
       maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 239), mark74, mark239, template220, [
       (EN.Certificate.SharedKeys.v29945, maskMove356), (EN.Certificate.SharedKeys.v39850,
       maskMove881)]⟩,
     ⟨(blockIndex 74), (blockIndex 240), mark74, mark240, template220, [
       (EN.Certificate.SharedKeys.v29944, maskMove356), (EN.Certificate.SharedKeys.v39832,
       maskMove881)]⟩,
     ⟨(blockIndex 74), (blockIndex 243), mark74, mark243, template220, [
       (EN.Certificate.SharedKeys.v29949, maskMove356), (EN.Certificate.SharedKeys.v39846,
       maskMove881)]⟩,
     ⟨(blockIndex 74), (blockIndex 244), mark74, mark244, template221, [
       (EN.Certificate.SharedKeys.v33878, maskMove362), (EN.Certificate.SharedKeys.v39869,
       maskMove885)]⟩,
     ⟨(blockIndex 74), (blockIndex 246), mark74, mark246, template221, [
       (EN.Certificate.SharedKeys.v33884, maskMove362), (EN.Certificate.SharedKeys.v39878,
       maskMove885)]⟩,
     ⟨(blockIndex 74), (blockIndex 247), mark74, mark247, template221, [
       (EN.Certificate.SharedKeys.v33883, maskMove362), (EN.Certificate.SharedKeys.v39883,
       maskMove885)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), mark74, mark248, template221, [
       (EN.Certificate.SharedKeys.v33882, maskMove362), (EN.Certificate.SharedKeys.v39859,
       maskMove885)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), mark74, mark249, template221, [
       (EN.Certificate.SharedKeys.v33877, maskMove362), (EN.Certificate.SharedKeys.v39886,
       maskMove885)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), mark74, mark250, template221, [
       (EN.Certificate.SharedKeys.v33880, maskMove362), (EN.Certificate.SharedKeys.v39887,
       maskMove887)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), mark74, mark251, template221, [
       (EN.Certificate.SharedKeys.v33879, maskMove362), (EN.Certificate.SharedKeys.v39869,
       maskMove887)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), mark74, mark254, template221, [
       (EN.Certificate.SharedKeys.v33885, maskMove362), (EN.Certificate.SharedKeys.v39883,
       maskMove887)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), mark74, mark255, template222, [
       (EN.Certificate.SharedKeys.v37010, maskMove442), (EN.Certificate.SharedKeys.v39920,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), mark74, mark257, template222, [
       (EN.Certificate.SharedKeys.v37012, maskMove442), (EN.Certificate.SharedKeys.v39927,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), mark74, mark258, template222, [
       (EN.Certificate.SharedKeys.v37013, maskMove442), (EN.Certificate.SharedKeys.v39931,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), mark74, mark259, template222, [
       (EN.Certificate.SharedKeys.v37009, maskMove442), (EN.Certificate.SharedKeys.v39934,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), mark74, mark260, template222, [
       (EN.Certificate.SharedKeys.v37010, maskMove444), (EN.Certificate.SharedKeys.v39935,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), mark74, mark262, template222, [
       (EN.Certificate.SharedKeys.v37013, maskMove444), (EN.Certificate.SharedKeys.v39898,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), mark74, mark263, template222, [
       (EN.Certificate.SharedKeys.v37014, maskMove442), (EN.Certificate.SharedKeys.v39913,
       maskMove957)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), mark74, mark264, template223, [
       (EN.Certificate.SharedKeys.v38197, maskMove448), (EN.Certificate.SharedKeys.v39981,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), mark74, mark266, template223, [
       (EN.Certificate.SharedKeys.v38206, maskMove448), (EN.Certificate.SharedKeys.v39988,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 267), mark74, mark267, template223, [
       (EN.Certificate.SharedKeys.v38212, maskMove448), (EN.Certificate.SharedKeys.v39992,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), mark74, mark268, template223, [
       (EN.Certificate.SharedKeys.v38188, maskMove448), (EN.Certificate.SharedKeys.v39950,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), mark74, mark269, template223, [
       (EN.Certificate.SharedKeys.v38224, maskMove448), (EN.Certificate.SharedKeys.v39995,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), mark74, mark270, template223, [
       (EN.Certificate.SharedKeys.v38225, maskMove448), (EN.Certificate.SharedKeys.v39996,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), mark74, mark272, template223, [
       (EN.Certificate.SharedKeys.v38217, maskMove448), (EN.Certificate.SharedKeys.v39959,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 273), mark74, mark273, template223, [
       (EN.Certificate.SharedKeys.v38221, maskMove448), (EN.Certificate.SharedKeys.v39974,
       maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), mark74, mark274, template224, [
       (EN.Certificate.SharedKeys.v37128, maskMove452), (EN.Certificate.SharedKeys.v40054,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), mark74, mark275, template224, [
       (EN.Certificate.SharedKeys.v37132, maskMove452), (EN.Certificate.SharedKeys.v40062,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), mark74, mark276, template224, [
       (EN.Certificate.SharedKeys.v37135, maskMove452), (EN.Certificate.SharedKeys.v40069,
       maskMove969)]⟩] (by checked_rfl)

end Representatives6016

namespace Representatives6048


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 277), mark74, mark277, template224, [
      (EN.Certificate.SharedKeys.v37136, maskMove452), (EN.Certificate.SharedKeys.v40075,
      maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 278), mark74, mark278, template224, [
       (EN.Certificate.SharedKeys.v37127, maskMove452), (EN.Certificate.SharedKeys.v40080,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), mark74, mark279, template224, [
       (EN.Certificate.SharedKeys.v37130, maskMove452), (EN.Certificate.SharedKeys.v40081,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), mark74, mark280, template224, [
       (EN.Certificate.SharedKeys.v37129, maskMove452), (EN.Certificate.SharedKeys.v40012,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), mark74, mark281, template224, [
       (EN.Certificate.SharedKeys.v37133, maskMove452), (EN.Certificate.SharedKeys.v40083,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), mark74, mark282, template224, [
       (EN.Certificate.SharedKeys.v37137, maskMove452), (EN.Certificate.SharedKeys.v40024,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), mark74, mark283, template224, [
       (EN.Certificate.SharedKeys.v37138, maskMove452), (EN.Certificate.SharedKeys.v40045,
       maskMove969)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), mark74, mark284, template225, [
       (EN.Certificate.SharedKeys.v38748, maskMove455), (EN.Certificate.SharedKeys.v40159,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), mark74, mark285, template225, [
       (EN.Certificate.SharedKeys.v38752, maskMove455), (EN.Certificate.SharedKeys.v40167,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), mark74, mark286, template225, [
       (EN.Certificate.SharedKeys.v38756, maskMove455), (EN.Certificate.SharedKeys.v40174,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), mark74, mark287, template225, [
       (EN.Certificate.SharedKeys.v38757, maskMove455), (EN.Certificate.SharedKeys.v40180,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), mark74, mark288, template225, [
       (EN.Certificate.SharedKeys.v38755, maskMove455), (EN.Certificate.SharedKeys.v40104,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 289), mark74, mark289, template225, [
       (EN.Certificate.SharedKeys.v38747, maskMove455), (EN.Certificate.SharedKeys.v40185,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), mark74, mark290, template225, [
       (EN.Certificate.SharedKeys.v38750, maskMove455), (EN.Certificate.SharedKeys.v40186,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), mark74, mark291, template225, [
       (EN.Certificate.SharedKeys.v38749, maskMove455), (EN.Certificate.SharedKeys.v40117,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), mark74, mark292, template225, [
       (EN.Certificate.SharedKeys.v38753, maskMove455), (EN.Certificate.SharedKeys.v40188,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 293), mark74, mark293, template225, [
       (EN.Certificate.SharedKeys.v38758, maskMove455), (EN.Certificate.SharedKeys.v40129,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), mark74, mark294, template225, [
       (EN.Certificate.SharedKeys.v38759, maskMove455), (EN.Certificate.SharedKeys.v40150,
       maskMove972)]⟩,
     ⟨(blockIndex 74), (blockIndex 316), mark74, mark316, template228, [
       (EN.Certificate.SharedKeys.v37512, maskMove488), (EN.Certificate.SharedKeys.v40242,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 318), mark74, mark318, template228, [
       (EN.Certificate.SharedKeys.v37515, maskMove488), (EN.Certificate.SharedKeys.v40249,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 319), mark74, mark319, template228, [
       (EN.Certificate.SharedKeys.v37516, maskMove488), (EN.Certificate.SharedKeys.v40253,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 320), mark74, mark320, template228, [
       (EN.Certificate.SharedKeys.v37511, maskMove488), (EN.Certificate.SharedKeys.v40256,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 321), mark74, mark321, template228, [
       (EN.Certificate.SharedKeys.v37513, maskMove488), (EN.Certificate.SharedKeys.v40257,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 322), mark74, mark322, template228, [
       (EN.Certificate.SharedKeys.v37512, maskMove490), (EN.Certificate.SharedKeys.v40209,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 325), mark74, mark325, template228, [
       (EN.Certificate.SharedKeys.v37515, maskMove490), (EN.Certificate.SharedKeys.v40220,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 326), mark74, mark326, template228, [
       (EN.Certificate.SharedKeys.v37516, maskMove490), (EN.Certificate.SharedKeys.v40235,
       maskMove1019)]⟩,
     ⟨(blockIndex 74), (blockIndex 327), mark74, mark327, template229, [
       (EN.Certificate.SharedKeys.v39802, maskMove496), (EN.Certificate.SharedKeys.v40318,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 329), mark74, mark329, template229, [
       (EN.Certificate.SharedKeys.v39806, maskMove496), (EN.Certificate.SharedKeys.v40325,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 330), mark74, mark330, template229, [
       (EN.Certificate.SharedKeys.v39807, maskMove496), (EN.Certificate.SharedKeys.v40329,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 331), mark74, mark331, template229, [
       (EN.Certificate.SharedKeys.v39805, maskMove496), (EN.Certificate.SharedKeys.v40273,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 332), mark74, mark332, template229, [
       (EN.Certificate.SharedKeys.v39801, maskMove496), (EN.Certificate.SharedKeys.v40332,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 333), mark74, mark333, template229, [
       (EN.Certificate.SharedKeys.v39803, maskMove496), (EN.Certificate.SharedKeys.v40333,
       maskMove1029)]⟩] (by checked_rfl)

end Representatives6048

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6080


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 334), mark74, mark334, template229, [
      (EN.Certificate.SharedKeys.v39802, maskMove498), (EN.Certificate.SharedKeys.v40285,
      maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 337), mark74, mark337, template229, [
       (EN.Certificate.SharedKeys.v39806, maskMove498), (EN.Certificate.SharedKeys.v40296,
       maskMove1029)]⟩,
     ⟨(blockIndex 74), (blockIndex 338), mark74, mark338, template229, [
       (EN.Certificate.SharedKeys.v39807, maskMove498), (EN.Certificate.SharedKeys.v40311,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template205, [
       (EN.Certificate.SharedKeys.v20399, maskMove182), (EN.Certificate.SharedKeys.v30971,
       maskMove708)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), mark75, mark76, template205, [
       (EN.Certificate.SharedKeys.v20400, maskMove183), (EN.Certificate.SharedKeys.v30966,
       maskMove709)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template205, [
       (EN.Certificate.SharedKeys.v20401, maskMove182), (EN.Certificate.SharedKeys.v30972,
       maskMove708)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), mark75, mark78, template205, [
       (EN.Certificate.SharedKeys.v20402, maskMove183), (EN.Certificate.SharedKeys.v30969,
       maskMove710)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), mark75, mark79, template206, [
       (EN.Certificate.SharedKeys.v21000, maskMove184), (EN.Certificate.SharedKeys.v31103,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), mark75, mark80, template206, [
       (EN.Certificate.SharedKeys.v21002, maskMove186), (EN.Certificate.SharedKeys.v31106,
       maskMove712)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), mark75, mark81, template206, [
       (EN.Certificate.SharedKeys.v21008, maskMove184), (EN.Certificate.SharedKeys.v31121,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), mark75, mark82, template206, [
       (EN.Certificate.SharedKeys.v21013, maskMove184), (EN.Certificate.SharedKeys.v31127,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), mark75, mark83, template206, [
       (EN.Certificate.SharedKeys.v21009, maskMove185), (EN.Certificate.SharedKeys.v31114,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), mark75, mark84, template206, [
       (EN.Certificate.SharedKeys.v21016, maskMove184), (EN.Certificate.SharedKeys.v31132,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), mark75, mark85, template206, [
       (EN.Certificate.SharedKeys.v21018, maskMove184), (EN.Certificate.SharedKeys.v31146,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), mark75, mark86, template206, [
       (EN.Certificate.SharedKeys.v21019, maskMove184), (EN.Certificate.SharedKeys.v31136,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), mark75, mark87, template206, [
       (EN.Certificate.SharedKeys.v21021, maskMove184), (EN.Certificate.SharedKeys.v31147,
       maskMove711)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), mark75, mark88, template206, [
       (EN.Certificate.SharedKeys.v21022, maskMove184), (EN.Certificate.SharedKeys.v31139,
       maskMove712)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), mark75, mark117, template207, [
       (EN.Certificate.SharedKeys.v26482, maskMove216), (EN.Certificate.SharedKeys.v36844,
       maskMove732)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), mark75, mark119, template207, [
       (EN.Certificate.SharedKeys.v26484, maskMove217), (EN.Certificate.SharedKeys.v36845,
       maskMove733)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), mark75, mark120, template207, [
       (EN.Certificate.SharedKeys.v26485, maskMove217), (EN.Certificate.SharedKeys.v36846,
       maskMove733)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), mark75, mark121, template207, [
       (EN.Certificate.SharedKeys.v26486, maskMove217), (EN.Certificate.SharedKeys.v36847,
       maskMove733)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), mark75, mark122, template208, [
       (EN.Certificate.SharedKeys.v26911, maskMove218), (EN.Certificate.SharedKeys.v36914,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), mark75, mark123, template208, [
       (EN.Certificate.SharedKeys.v26922, maskMove218), (EN.Certificate.SharedKeys.v36924,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), mark75, mark124, template208, [
       (EN.Certificate.SharedKeys.v26932, maskMove218), (EN.Certificate.SharedKeys.v36933,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), mark75, mark125, template208, [
       (EN.Certificate.SharedKeys.v26949, maskMove218), (EN.Certificate.SharedKeys.v36939,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), mark75, mark126, template208, [
       (EN.Certificate.SharedKeys.v26941, maskMove218), (EN.Certificate.SharedKeys.v36924,
       maskMove735)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), mark75, mark127, template208, [
       (EN.Certificate.SharedKeys.v26956, maskMove218), (EN.Certificate.SharedKeys.v36945,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), mark75, mark128, template208, [
       (EN.Certificate.SharedKeys.v26962, maskMove218), (EN.Certificate.SharedKeys.v36951,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), mark75, mark129, template208, [
       (EN.Certificate.SharedKeys.v26963, maskMove218), (EN.Certificate.SharedKeys.v36945,
       maskMove735)]⟩,
     ⟨(blockIndex 75), (blockIndex 130), mark75, mark130, template208, [
       (EN.Certificate.SharedKeys.v26965, maskMove218), (EN.Certificate.SharedKeys.v36953,
       maskMove734)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), mark75, mark131, template208, [
       (EN.Certificate.SharedKeys.v26967, maskMove218), (EN.Certificate.SharedKeys.v36953,
       maskMove735)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template209, [
       (EN.Certificate.SharedKeys.v26493, maskMove258), (EN.Certificate.SharedKeys.v36856,
       maskMove768)]⟩] (by checked_rfl)

end Representatives6080

namespace Representatives6112


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template209, [
      (EN.Certificate.SharedKeys.v26490, maskMove258), (EN.Certificate.SharedKeys.v36852,
      maskMove768)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template209, [
       (EN.Certificate.SharedKeys.v26494, maskMove259), (EN.Certificate.SharedKeys.v36857,
       maskMove769)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template210, [
       (EN.Certificate.SharedKeys.v26925, maskMove260), (EN.Certificate.SharedKeys.v36926,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template210, [
       (EN.Certificate.SharedKeys.v26914, maskMove260), (EN.Certificate.SharedKeys.v36916,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template210, [
       (EN.Certificate.SharedKeys.v26935, maskMove260), (EN.Certificate.SharedKeys.v36935,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template210, [
       (EN.Certificate.SharedKeys.v26952, maskMove260), (EN.Certificate.SharedKeys.v36941,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template210, [
       (EN.Certificate.SharedKeys.v26944, maskMove260), (EN.Certificate.SharedKeys.v36928,
       maskMove771)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template210, [
       (EN.Certificate.SharedKeys.v26959, maskMove260), (EN.Certificate.SharedKeys.v36947,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template210, [
       (EN.Certificate.SharedKeys.v26977, maskMove260), (EN.Certificate.SharedKeys.v36958,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template210, [
       (EN.Certificate.SharedKeys.v26965, maskMove260), (EN.Certificate.SharedKeys.v36953,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template210, [
       (EN.Certificate.SharedKeys.v26970, maskMove260), (EN.Certificate.SharedKeys.v36949,
       maskMove771)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template210, [
       (EN.Certificate.SharedKeys.v26979, maskMove260), (EN.Certificate.SharedKeys.v36960,
       maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template211, [
       (EN.Certificate.SharedKeys.v28966, maskMove263), (EN.Certificate.SharedKeys.v37930,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template211, [
       (EN.Certificate.SharedKeys.v28970, maskMove264), (EN.Certificate.SharedKeys.v37933,
       maskMove777)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template211, [
       (EN.Certificate.SharedKeys.v28982, maskMove263), (EN.Certificate.SharedKeys.v37941,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template211, [
       (EN.Certificate.SharedKeys.v28983, maskMove263), (EN.Certificate.SharedKeys.v37948,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template211, [
       (EN.Certificate.SharedKeys.v28959, maskMove263), (EN.Certificate.SharedKeys.v37954,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template211, [
       (EN.Certificate.SharedKeys.v28976, maskMove263), (EN.Certificate.SharedKeys.v37966,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template211, [
       (EN.Certificate.SharedKeys.v28977, maskMove263), (EN.Certificate.SharedKeys.v37959,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), mark75, mark158, template211, [
       (EN.Certificate.SharedKeys.v28979, maskMove263), (EN.Certificate.SharedKeys.v37968,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), mark75, mark159, template211, [
       (EN.Certificate.SharedKeys.v28980, maskMove263), (EN.Certificate.SharedKeys.v37962,
       maskMove777)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), mark75, mark160, template211, [
       (EN.Certificate.SharedKeys.v28984, maskMove263), (EN.Certificate.SharedKeys.v37970,
       maskMove776)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), mark75, mark161, template212, [
       (EN.Certificate.SharedKeys.v30832, maskMove267), (EN.Certificate.SharedKeys.v37984,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), mark75, mark162, template212, [
       (EN.Certificate.SharedKeys.v30834, maskMove269), (EN.Certificate.SharedKeys.v37987,
       maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), mark75, mark163, template212, [
       (EN.Certificate.SharedKeys.v30841, maskMove267), (EN.Certificate.SharedKeys.v37992,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), mark75, mark164, template212, [
       (EN.Certificate.SharedKeys.v30847, maskMove267), (EN.Certificate.SharedKeys.v37996,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), mark75, mark165, template212, [
       (EN.Certificate.SharedKeys.v30842, maskMove268), (EN.Certificate.SharedKeys.v37987,
       maskMove785)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), mark75, mark166, template212, [
       (EN.Certificate.SharedKeys.v30851, maskMove267), (EN.Certificate.SharedKeys.v38000,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), mark75, mark167, template212, [
       (EN.Certificate.SharedKeys.v30854, maskMove267), (EN.Certificate.SharedKeys.v38004,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), mark75, mark168, template212, [
       (EN.Certificate.SharedKeys.v30855, maskMove267), (EN.Certificate.SharedKeys.v38000,
       maskMove783)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), mark75, mark169, template212, [
       (EN.Certificate.SharedKeys.v30857, maskMove267), (EN.Certificate.SharedKeys.v38006,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), mark75, mark170, template212, [
       (EN.Certificate.SharedKeys.v30858, maskMove267), (EN.Certificate.SharedKeys.v38002,
       maskMove786)]⟩] (by checked_rfl)

end Representatives6112

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6144


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 171), mark75, mark171, template212, [
      (EN.Certificate.SharedKeys.v30860, maskMove267), (EN.Certificate.SharedKeys.v38006,
      maskMove783)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), mark75, mark172, template213, [
       (EN.Certificate.SharedKeys.v08943, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), mark75, mark173, template214, [
       (EN.Certificate.SharedKeys.v28109, maskMove312), (EN.Certificate.SharedKeys.v38361,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), mark75, mark174, template213, [
       (EN.Certificate.SharedKeys.v08957, maskMove30)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), mark75, mark175, template214, [
       (EN.Certificate.SharedKeys.v28112, maskMove313), (EN.Certificate.SharedKeys.v38363,
       maskMove848)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), mark75, mark176, template213, [
       (EN.Certificate.SharedKeys.v08989, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), mark75, mark177, template214, [
       (EN.Certificate.SharedKeys.v28123, maskMove312), (EN.Certificate.SharedKeys.v38370,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), mark75, mark178, template213, [
       (EN.Certificate.SharedKeys.v09015, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), mark75, mark179, template214, [
       (EN.Certificate.SharedKeys.v28121, maskMove312), (EN.Certificate.SharedKeys.v38376,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), mark75, mark180, template213, [
       (EN.Certificate.SharedKeys.v09035, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), mark75, mark181, template214, [
       (EN.Certificate.SharedKeys.v28103, maskMove312), (EN.Certificate.SharedKeys.v38388,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), mark75, mark182, template213, [
       (EN.Certificate.SharedKeys.v09049, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), mark75, mark183, template214, [
       (EN.Certificate.SharedKeys.v28117, maskMove312), (EN.Certificate.SharedKeys.v38393,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), mark75, mark184, template213, [
       (EN.Certificate.SharedKeys.v09063, maskMove29)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), mark75, mark185, template214, [
       (EN.Certificate.SharedKeys.v28119, maskMove312), (EN.Certificate.SharedKeys.v38394,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), mark75, mark186, template214, [
       (EN.Certificate.SharedKeys.v28122, maskMove312), (EN.Certificate.SharedKeys.v38385,
       maskMove847)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), mark75, mark187, template215, [
       (EN.Certificate.SharedKeys.v32560, maskMove318), (EN.Certificate.SharedKeys.v38412,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), mark75, mark188, template215, [
       (EN.Certificate.SharedKeys.v32563, maskMove320), (EN.Certificate.SharedKeys.v38414,
       maskMove852)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), mark75, mark189, template215, [
       (EN.Certificate.SharedKeys.v32573, maskMove318), (EN.Certificate.SharedKeys.v38421,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), mark75, mark190, template215, [
       (EN.Certificate.SharedKeys.v32572, maskMove318), (EN.Certificate.SharedKeys.v38427,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), mark75, mark191, template215, [
       (EN.Certificate.SharedKeys.v32572, maskMove319), (EN.Certificate.SharedKeys.v38403,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), mark75, mark192, template215, [
       (EN.Certificate.SharedKeys.v32554, maskMove318), (EN.Certificate.SharedKeys.v38439,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), mark75, mark193, template215, [
       (EN.Certificate.SharedKeys.v32568, maskMove318), (EN.Certificate.SharedKeys.v38444,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), mark75, mark194, template215, [
       (EN.Certificate.SharedKeys.v32570, maskMove318), (EN.Certificate.SharedKeys.v38445,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), mark75, mark195, template215, [
       (EN.Certificate.SharedKeys.v32574, maskMove318), (EN.Certificate.SharedKeys.v38436,
       maskMove851)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), mark75, mark196, template216, [
       (EN.Certificate.SharedKeys.v28721, maskMove327), (EN.Certificate.SharedKeys.v38963,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), mark75, mark197, template216, [
       (EN.Certificate.SharedKeys.v28733, maskMove327), (EN.Certificate.SharedKeys.v38974,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), mark75, mark198, template216, [
       (EN.Certificate.SharedKeys.v28738, maskMove327), (EN.Certificate.SharedKeys.v38984,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), mark75, mark199, template216, [
       (EN.Certificate.SharedKeys.v28736, maskMove327), (EN.Certificate.SharedKeys.v38993,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), mark75, mark200, template216, [
       (EN.Certificate.SharedKeys.v28711, maskMove327), (EN.Certificate.SharedKeys.v39019,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), mark75, mark201, template216, [
       (EN.Certificate.SharedKeys.v28730, maskMove327), (EN.Certificate.SharedKeys.v39026,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), mark75, mark202, template216, [
       (EN.Certificate.SharedKeys.v28731, maskMove327), (EN.Certificate.SharedKeys.v39001,
       maskMove855)]⟩] (by checked_rfl)

end Representatives6144

namespace Representatives6176


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 203), mark75, mark203, template216, [
      (EN.Certificate.SharedKeys.v28734, maskMove327), (EN.Certificate.SharedKeys.v39028,
      maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), mark75, mark204, template216, [
       (EN.Certificate.SharedKeys.v28737, maskMove327), (EN.Certificate.SharedKeys.v39014,
       maskMove855)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), mark75, mark205, template217, [
       (EN.Certificate.SharedKeys.v32788, maskMove332), (EN.Certificate.SharedKeys.v39054,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), mark75, mark206, template217, [
       (EN.Certificate.SharedKeys.v32809, maskMove332), (EN.Certificate.SharedKeys.v39065,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), mark75, mark207, template217, [
       (EN.Certificate.SharedKeys.v32814, maskMove332), (EN.Certificate.SharedKeys.v39075,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), mark75, mark208, template217, [
       (EN.Certificate.SharedKeys.v32813, maskMove332), (EN.Certificate.SharedKeys.v39084,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), mark75, mark209, template217, [
       (EN.Certificate.SharedKeys.v32812, maskMove332), (EN.Certificate.SharedKeys.v39042,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), mark75, mark210, template217, [
       (EN.Certificate.SharedKeys.v32777, maskMove332), (EN.Certificate.SharedKeys.v39110,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), mark75, mark211, template217, [
       (EN.Certificate.SharedKeys.v32807, maskMove332), (EN.Certificate.SharedKeys.v39117,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), mark75, mark212, template217, [
       (EN.Certificate.SharedKeys.v32798, maskMove332), (EN.Certificate.SharedKeys.v39092,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), mark75, mark213, template217, [
       (EN.Certificate.SharedKeys.v32810, maskMove332), (EN.Certificate.SharedKeys.v39119,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), mark75, mark214, template217, [
       (EN.Certificate.SharedKeys.v32815, maskMove332), (EN.Certificate.SharedKeys.v39105,
       maskMove857)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), mark75, mark215, template218, [
       (EN.Certificate.SharedKeys.v28755, maskMove348), (EN.Certificate.SharedKeys.v38976,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), mark75, mark216, template218, [
       (EN.Certificate.SharedKeys.v28725, maskMove348), (EN.Certificate.SharedKeys.v38965,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), mark75, mark217, template218, [
       (EN.Certificate.SharedKeys.v28764, maskMove348), (EN.Certificate.SharedKeys.v38986,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), mark75, mark218, template218, [
       (EN.Certificate.SharedKeys.v28762, maskMove348), (EN.Certificate.SharedKeys.v38995,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), mark75, mark219, template218, [
       (EN.Certificate.SharedKeys.v28715, maskMove348), (EN.Certificate.SharedKeys.v39021,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), mark75, mark220, template218, [
       (EN.Certificate.SharedKeys.v28760, maskMove348), (EN.Certificate.SharedKeys.v39031,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), mark75, mark221, template218, [
       (EN.Certificate.SharedKeys.v28734, maskMove348), (EN.Certificate.SharedKeys.v39028,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), mark75, mark222, template218, [
       (EN.Certificate.SharedKeys.v28742, maskMove348), (EN.Certificate.SharedKeys.v39003,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), mark75, mark223, template218, [
       (EN.Certificate.SharedKeys.v28763, maskMove348), (EN.Certificate.SharedKeys.v39016,
       maskMove875)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), mark75, mark224, template219, [
       (EN.Certificate.SharedKeys.v32825, maskMove353), (EN.Certificate.SharedKeys.v39067,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), mark75, mark225, template219, [
       (EN.Certificate.SharedKeys.v32791, maskMove353), (EN.Certificate.SharedKeys.v39056,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), mark75, mark226, template219, [
       (EN.Certificate.SharedKeys.v32835, maskMove353), (EN.Certificate.SharedKeys.v39077,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), mark75, mark227, template219, [
       (EN.Certificate.SharedKeys.v32834, maskMove353), (EN.Certificate.SharedKeys.v39086,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), mark75, mark228, template219, [
       (EN.Certificate.SharedKeys.v32833, maskMove353), (EN.Certificate.SharedKeys.v39044,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 229), mark75, mark229, template219, [
       (EN.Certificate.SharedKeys.v32780, maskMove353), (EN.Certificate.SharedKeys.v39112,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 230), mark75, mark230, template219, [
       (EN.Certificate.SharedKeys.v32831, maskMove353), (EN.Certificate.SharedKeys.v39122,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 231), mark75, mark231, template219, [
       (EN.Certificate.SharedKeys.v32810, maskMove353), (EN.Certificate.SharedKeys.v39119,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 232), mark75, mark232, template219, [
       (EN.Certificate.SharedKeys.v32801, maskMove353), (EN.Certificate.SharedKeys.v39094,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 233), mark75, mark233, template219, [
       (EN.Certificate.SharedKeys.v32836, maskMove353), (EN.Certificate.SharedKeys.v39107,
       maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 234), mark75, mark234, template220, [
       (EN.Certificate.SharedKeys.v29952, maskMove356), (EN.Certificate.SharedKeys.v39834,
       maskMove879)]⟩] (by checked_rfl)

end Representatives6176

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6208


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 235), mark75, mark235, template220, [
      (EN.Certificate.SharedKeys.v29956, maskMove357), (EN.Certificate.SharedKeys.v39836,
      maskMove880)]⟩,
     ⟨(blockIndex 75), (blockIndex 236), mark75, mark236, template220, [
       (EN.Certificate.SharedKeys.v29975, maskMove356), (EN.Certificate.SharedKeys.v39843,
       maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 237), mark75, mark237, template220, [
       (EN.Certificate.SharedKeys.v29974, maskMove356), (EN.Certificate.SharedKeys.v39848,
       maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 238), mark75, mark238, template220, [
       (EN.Certificate.SharedKeys.v29945, maskMove356), (EN.Certificate.SharedKeys.v39850,
       maskMove881)]⟩,
     ⟨(blockIndex 75), (blockIndex 239), mark75, mark239, template220, [
       (EN.Certificate.SharedKeys.v29970, maskMove356), (EN.Certificate.SharedKeys.v39851,
       maskMove881)]⟩,
     ⟨(blockIndex 75), (blockIndex 240), mark75, mark240, template220, [
       (EN.Certificate.SharedKeys.v29962, maskMove356), (EN.Certificate.SharedKeys.v39833,
       maskMove881)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), mark75, mark241, template220, [
       (EN.Certificate.SharedKeys.v29972, maskMove356), (EN.Certificate.SharedKeys.v39853,
       maskMove881)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), mark75, mark242, template220, [
       (EN.Certificate.SharedKeys.v29965, maskMove357), (EN.Certificate.SharedKeys.v39835,
       maskMove882)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), mark75, mark243, template220, [
       (EN.Certificate.SharedKeys.v29976, maskMove356), (EN.Certificate.SharedKeys.v39847,
       maskMove881)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), mark75, mark244, template221, [
       (EN.Certificate.SharedKeys.v33888, maskMove362), (EN.Certificate.SharedKeys.v39871,
       maskMove885)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), mark75, mark245, template221, [
       (EN.Certificate.SharedKeys.v33892, maskMove363), (EN.Certificate.SharedKeys.v39873,
       maskMove886)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), mark75, mark246, template221, [
       (EN.Certificate.SharedKeys.v33914, maskMove362), (EN.Certificate.SharedKeys.v39880,
       maskMove885)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), mark75, mark247, template221, [
       (EN.Certificate.SharedKeys.v33913, maskMove362), (EN.Certificate.SharedKeys.v39885,
       maskMove885)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), mark75, mark248, template221, [
       (EN.Certificate.SharedKeys.v33912, maskMove362), (EN.Certificate.SharedKeys.v39860,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), mark75, mark249, template221, [
       (EN.Certificate.SharedKeys.v33880, maskMove362), (EN.Certificate.SharedKeys.v39887,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), mark75, mark250, template221, [
       (EN.Certificate.SharedKeys.v33908, maskMove362), (EN.Certificate.SharedKeys.v39888,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), mark75, mark251, template221, [
       (EN.Certificate.SharedKeys.v33899, maskMove362), (EN.Certificate.SharedKeys.v39870,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), mark75, mark252, template221, [
       (EN.Certificate.SharedKeys.v33910, maskMove362), (EN.Certificate.SharedKeys.v39890,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), mark75, mark253, template221, [
       (EN.Certificate.SharedKeys.v33902, maskMove363), (EN.Certificate.SharedKeys.v39872,
       maskMove888)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), mark75, mark254, template221, [
       (EN.Certificate.SharedKeys.v33915, maskMove362), (EN.Certificate.SharedKeys.v39884,
       maskMove887)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), mark75, mark255, template222, [
       (EN.Certificate.SharedKeys.v37016, maskMove442), (EN.Certificate.SharedKeys.v39921,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), mark75, mark256, template222, [
       (EN.Certificate.SharedKeys.v37019, maskMove444), (EN.Certificate.SharedKeys.v39923,
       maskMove958)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), mark75, mark257, template222, [
       (EN.Certificate.SharedKeys.v37021, maskMove444), (EN.Certificate.SharedKeys.v39928,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), mark75, mark258, template222, [
       (EN.Certificate.SharedKeys.v37023, maskMove444), (EN.Certificate.SharedKeys.v39932,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), mark75, mark259, template222, [
       (EN.Certificate.SharedKeys.v37010, maskMove444), (EN.Certificate.SharedKeys.v39935,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), mark75, mark260, template222, [
       (EN.Certificate.SharedKeys.v37015, maskMove444), (EN.Certificate.SharedKeys.v39937,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), mark75, mark261, template222, [
       (EN.Certificate.SharedKeys.v37018, maskMove444), (EN.Certificate.SharedKeys.v39939,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 262), mark75, mark262, template222, [
       (EN.Certificate.SharedKeys.v37022, maskMove444), (EN.Certificate.SharedKeys.v39899,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), mark75, mark263, template222, [
       (EN.Certificate.SharedKeys.v37024, maskMove444), (EN.Certificate.SharedKeys.v39914,
       maskMove957)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), mark75, mark264, template223, [
       (EN.Certificate.SharedKeys.v38198, maskMove448), (EN.Certificate.SharedKeys.v39982,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), mark75, mark265, template223, [
       (EN.Certificate.SharedKeys.v38200, maskMove449), (EN.Certificate.SharedKeys.v39984,
       maskMove964)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), mark75, mark266, template223, [
       (EN.Certificate.SharedKeys.v38207, maskMove448), (EN.Certificate.SharedKeys.v39989,
       maskMove963)]⟩] (by checked_rfl)

end Representatives6208

namespace Representatives6240


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 267), mark75, mark267, template223, [
      (EN.Certificate.SharedKeys.v38213, maskMove448), (EN.Certificate.SharedKeys.v39993,
      maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), mark75, mark268, template223, [
       (EN.Certificate.SharedKeys.v38189, maskMove448), (EN.Certificate.SharedKeys.v39951,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), mark75, mark269, template223, [
       (EN.Certificate.SharedKeys.v38225, maskMove448), (EN.Certificate.SharedKeys.v39996,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), mark75, mark270, template223, [
       (EN.Certificate.SharedKeys.v38227, maskMove448), (EN.Certificate.SharedKeys.v39998,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), mark75, mark271, template223, [
       (EN.Certificate.SharedKeys.v38229, maskMove448), (EN.Certificate.SharedKeys.v40000,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), mark75, mark272, template223, [
       (EN.Certificate.SharedKeys.v38218, maskMove448), (EN.Certificate.SharedKeys.v39960,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), mark75, mark273, template223, [
       (EN.Certificate.SharedKeys.v38222, maskMove448), (EN.Certificate.SharedKeys.v39975,
       maskMove963)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), mark75, mark274, template224, [
       (EN.Certificate.SharedKeys.v37141, maskMove452), (EN.Certificate.SharedKeys.v40055,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), mark75, mark275, template224, [
       (EN.Certificate.SharedKeys.v37162, maskMove452), (EN.Certificate.SharedKeys.v40063,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), mark75, mark276, template224, [
       (EN.Certificate.SharedKeys.v37165, maskMove452), (EN.Certificate.SharedKeys.v40070,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), mark75, mark277, template224, [
       (EN.Certificate.SharedKeys.v37166, maskMove452), (EN.Certificate.SharedKeys.v40076,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 278), mark75, mark278, template224, [
       (EN.Certificate.SharedKeys.v37130, maskMove452), (EN.Certificate.SharedKeys.v40081,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), mark75, mark279, template224, [
       (EN.Certificate.SharedKeys.v37160, maskMove452), (EN.Certificate.SharedKeys.v40085,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 280), mark75, mark280, template224, [
       (EN.Certificate.SharedKeys.v37151, maskMove452), (EN.Certificate.SharedKeys.v40013,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), mark75, mark281, template224, [
       (EN.Certificate.SharedKeys.v37163, maskMove452), (EN.Certificate.SharedKeys.v40087,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), mark75, mark282, template224, [
       (EN.Certificate.SharedKeys.v37167, maskMove452), (EN.Certificate.SharedKeys.v40025,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 283), mark75, mark283, template224, [
       (EN.Certificate.SharedKeys.v37168, maskMove452), (EN.Certificate.SharedKeys.v40046,
       maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), mark75, mark284, template225, [
       (EN.Certificate.SharedKeys.v38762, maskMove455), (EN.Certificate.SharedKeys.v40160,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), mark75, mark285, template225, [
       (EN.Certificate.SharedKeys.v38772, maskMove454), (EN.Certificate.SharedKeys.v40168,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), mark75, mark286, template225, [
       (EN.Certificate.SharedKeys.v38780, maskMove455), (EN.Certificate.SharedKeys.v40175,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), mark75, mark287, template225, [
       (EN.Certificate.SharedKeys.v38781, maskMove455), (EN.Certificate.SharedKeys.v40181,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), mark75, mark288, template225, [
       (EN.Certificate.SharedKeys.v38756, maskMove454), (EN.Certificate.SharedKeys.v40105,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), mark75, mark289, template225, [
       (EN.Certificate.SharedKeys.v38750, maskMove455), (EN.Certificate.SharedKeys.v40186,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 290), mark75, mark290, template225, [
       (EN.Certificate.SharedKeys.v38776, maskMove455), (EN.Certificate.SharedKeys.v40190,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), mark75, mark291, template225, [
       (EN.Certificate.SharedKeys.v38767, maskMove455), (EN.Certificate.SharedKeys.v40118,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), mark75, mark292, template225, [
       (EN.Certificate.SharedKeys.v38778, maskMove455), (EN.Certificate.SharedKeys.v40192,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), mark75, mark293, template225, [
       (EN.Certificate.SharedKeys.v38782, maskMove455), (EN.Certificate.SharedKeys.v40130,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 294), mark75, mark294, template225, [
       (EN.Certificate.SharedKeys.v38783, maskMove455), (EN.Certificate.SharedKeys.v40151,
       maskMove972)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), mark75, mark295, template226, [
       (EN.Certificate.SharedKeys.v37178, maskMove483), (EN.Certificate.SharedKeys.v40065,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), mark75, mark296, template226, [
       (EN.Certificate.SharedKeys.v37144, maskMove483), (EN.Certificate.SharedKeys.v40057,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), mark75, mark297, template226, [
       (EN.Certificate.SharedKeys.v37186, maskMove483), (EN.Certificate.SharedKeys.v40072,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), mark75, mark298, template226, [
       (EN.Certificate.SharedKeys.v37187, maskMove483), (EN.Certificate.SharedKeys.v40078,
       maskMove1013)]⟩] (by checked_rfl)

end Representatives6240

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6272


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 299), mark75, mark299, template226, [
      (EN.Certificate.SharedKeys.v37133, maskMove483), (EN.Certificate.SharedKeys.v40083,
      maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), mark75, mark300, template226, [
       (EN.Certificate.SharedKeys.v37184, maskMove483), (EN.Certificate.SharedKeys.v40092,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), mark75, mark301, template226, [
       (EN.Certificate.SharedKeys.v37163, maskMove483), (EN.Certificate.SharedKeys.v40087,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 302), mark75, mark302, template226, [
       (EN.Certificate.SharedKeys.v37154, maskMove483), (EN.Certificate.SharedKeys.v40015,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 303), mark75, mark303, template226, [
       (EN.Certificate.SharedKeys.v37188, maskMove483), (EN.Certificate.SharedKeys.v40027,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 304), mark75, mark304, template226, [
       (EN.Certificate.SharedKeys.v37189, maskMove483), (EN.Certificate.SharedKeys.v40048,
       maskMove1013)]⟩,
     ⟨(blockIndex 75), (blockIndex 305), mark75, mark305, template227, [
       (EN.Certificate.SharedKeys.v38774, maskMove485), (EN.Certificate.SharedKeys.v40170,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 306), mark75, mark306, template227, [
       (EN.Certificate.SharedKeys.v38764, maskMove486), (EN.Certificate.SharedKeys.v40162,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 307), mark75, mark307, template227, [
       (EN.Certificate.SharedKeys.v38782, maskMove485), (EN.Certificate.SharedKeys.v40177,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 308), mark75, mark308, template227, [
       (EN.Certificate.SharedKeys.v38788, maskMove485), (EN.Certificate.SharedKeys.v40183,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 309), mark75, mark309, template227, [
       (EN.Certificate.SharedKeys.v38758, maskMove485), (EN.Certificate.SharedKeys.v40107,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 310), mark75, mark310, template227, [
       (EN.Certificate.SharedKeys.v38753, maskMove486), (EN.Certificate.SharedKeys.v40188,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 311), mark75, mark311, template227, [
       (EN.Certificate.SharedKeys.v38790, maskMove486), (EN.Certificate.SharedKeys.v40197,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 312), mark75, mark312, template227, [
       (EN.Certificate.SharedKeys.v38778, maskMove486), (EN.Certificate.SharedKeys.v40192,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 313), mark75, mark313, template227, [
       (EN.Certificate.SharedKeys.v38770, maskMove486), (EN.Certificate.SharedKeys.v40120,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 314), mark75, mark314, template227, [
       (EN.Certificate.SharedKeys.v38792, maskMove486), (EN.Certificate.SharedKeys.v40132,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 315), mark75, mark315, template227, [
       (EN.Certificate.SharedKeys.v38793, maskMove486), (EN.Certificate.SharedKeys.v40153,
       maskMove1016)]⟩,
     ⟨(blockIndex 75), (blockIndex 316), mark75, mark316, template228, [
       (EN.Certificate.SharedKeys.v37519, maskMove488), (EN.Certificate.SharedKeys.v40243,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 317), mark75, mark317, template228, [
       (EN.Certificate.SharedKeys.v37523, maskMove489), (EN.Certificate.SharedKeys.v40245,
       maskMove1020)]⟩,
     ⟨(blockIndex 75), (blockIndex 318), mark75, mark318, template228, [
       (EN.Certificate.SharedKeys.v37533, maskMove488), (EN.Certificate.SharedKeys.v40250,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 319), mark75, mark319, template228, [
       (EN.Certificate.SharedKeys.v37534, maskMove488), (EN.Certificate.SharedKeys.v40254,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 320), mark75, mark320, template228, [
       (EN.Certificate.SharedKeys.v37513, maskMove488), (EN.Certificate.SharedKeys.v40257,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 321), mark75, mark321, template228, [
       (EN.Certificate.SharedKeys.v37529, maskMove488), (EN.Certificate.SharedKeys.v40259,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 322), mark75, mark322, template228, [
       (EN.Certificate.SharedKeys.v37519, maskMove490), (EN.Certificate.SharedKeys.v40210,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 323), mark75, mark323, template228, [
       (EN.Certificate.SharedKeys.v37531, maskMove488), (EN.Certificate.SharedKeys.v40261,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 324), mark75, mark324, template228, [
       (EN.Certificate.SharedKeys.v37523, maskMove491), (EN.Certificate.SharedKeys.v40212,
       maskMove1020)]⟩,
     ⟨(blockIndex 75), (blockIndex 325), mark75, mark325, template228, [
       (EN.Certificate.SharedKeys.v37533, maskMove490), (EN.Certificate.SharedKeys.v40221,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 326), mark75, mark326, template228, [
       (EN.Certificate.SharedKeys.v37534, maskMove490), (EN.Certificate.SharedKeys.v40236,
       maskMove1019)]⟩,
     ⟨(blockIndex 75), (blockIndex 327), mark75, mark327, template229, [
       (EN.Certificate.SharedKeys.v39810, maskMove496), (EN.Certificate.SharedKeys.v40319,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 328), mark75, mark328, template229, [
       (EN.Certificate.SharedKeys.v39813, maskMove497), (EN.Certificate.SharedKeys.v40321,
       maskMove1030)]⟩,
     ⟨(blockIndex 75), (blockIndex 329), mark75, mark329, template229, [
       (EN.Certificate.SharedKeys.v39819, maskMove496), (EN.Certificate.SharedKeys.v40326,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 330), mark75, mark330, template229, [
       (EN.Certificate.SharedKeys.v39820, maskMove496), (EN.Certificate.SharedKeys.v40330,
       maskMove1029)]⟩] (by checked_rfl)

end Representatives6272

namespace Representatives6304


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 331), mark75, mark331, template229, [
      (EN.Certificate.SharedKeys.v39806, maskMove494), (EN.Certificate.SharedKeys.v40274,
      maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 332), mark75, mark332, template229, [
       (EN.Certificate.SharedKeys.v39803, maskMove496), (EN.Certificate.SharedKeys.v40333,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 333), mark75, mark333, template229, [
       (EN.Certificate.SharedKeys.v39815, maskMove496), (EN.Certificate.SharedKeys.v40335,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 334), mark75, mark334, template229, [
       (EN.Certificate.SharedKeys.v39810, maskMove498), (EN.Certificate.SharedKeys.v40286,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 335), mark75, mark335, template229, [
       (EN.Certificate.SharedKeys.v39817, maskMove496), (EN.Certificate.SharedKeys.v40337,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 336), mark75, mark336, template229, [
       (EN.Certificate.SharedKeys.v39813, maskMove499), (EN.Certificate.SharedKeys.v40288,
       maskMove1030)]⟩,
     ⟨(blockIndex 75), (blockIndex 337), mark75, mark337, template229, [
       (EN.Certificate.SharedKeys.v39819, maskMove498), (EN.Certificate.SharedKeys.v40297,
       maskMove1029)]⟩,
     ⟨(blockIndex 75), (blockIndex 338), mark75, mark338, template229, [
       (EN.Certificate.SharedKeys.v39820, maskMove498), (EN.Certificate.SharedKeys.v40312,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), mark76, mark76, template205, [
       (EN.Certificate.SharedKeys.v20406, maskMove182), (EN.Certificate.SharedKeys.v30965,
       maskMove708)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), mark76, mark78, template205, [
       (EN.Certificate.SharedKeys.v20408, maskMove182), (EN.Certificate.SharedKeys.v30968,
       maskMove708)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), mark76, mark79, template206, [
       (EN.Certificate.SharedKeys.v21001, maskMove184), (EN.Certificate.SharedKeys.v31102,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), mark76, mark80, template206, [
       (EN.Certificate.SharedKeys.v21003, maskMove186), (EN.Certificate.SharedKeys.v31105,
       maskMove712)]⟩,
     ⟨(blockIndex 76), (blockIndex 81), mark76, mark81, template206, [
       (EN.Certificate.SharedKeys.v21010, maskMove184), (EN.Certificate.SharedKeys.v31120,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), mark76, mark82, template206, [
       (EN.Certificate.SharedKeys.v21014, maskMove184), (EN.Certificate.SharedKeys.v31126,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), mark76, mark83, template206, [
       (EN.Certificate.SharedKeys.v21010, maskMove185), (EN.Certificate.SharedKeys.v31113,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), mark76, mark84, template206, [
       (EN.Certificate.SharedKeys.v21017, maskMove184), (EN.Certificate.SharedKeys.v31131,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), mark76, mark85, template206, [
       (EN.Certificate.SharedKeys.v21020, maskMove184), (EN.Certificate.SharedKeys.v31142,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), mark76, mark86, template206, [
       (EN.Certificate.SharedKeys.v21020, maskMove185), (EN.Certificate.SharedKeys.v31135,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), mark76, mark87, template206, [
       (EN.Certificate.SharedKeys.v21023, maskMove186), (EN.Certificate.SharedKeys.v31144,
       maskMove711)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), mark76, mark88, template206, [
       (EN.Certificate.SharedKeys.v21023, maskMove187), (EN.Certificate.SharedKeys.v31138,
       maskMove712)]⟩,
     ⟨(blockIndex 76), (blockIndex 119), mark76, mark119, template207, [
       (EN.Certificate.SharedKeys.v26489, maskMove216), (EN.Certificate.SharedKeys.v36851,
       maskMove732)]⟩,
     ⟨(blockIndex 76), (blockIndex 121), mark76, mark121, template207, [
       (EN.Certificate.SharedKeys.v26491, maskMove217), (EN.Certificate.SharedKeys.v36853,
       maskMove733)]⟩,
     ⟨(blockIndex 76), (blockIndex 122), mark76, mark122, template208, [
       (EN.Certificate.SharedKeys.v26913, maskMove218), (EN.Certificate.SharedKeys.v36915,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 123), mark76, mark123, template208, [
       (EN.Certificate.SharedKeys.v26924, maskMove218), (EN.Certificate.SharedKeys.v36925,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 124), mark76, mark124, template208, [
       (EN.Certificate.SharedKeys.v26934, maskMove218), (EN.Certificate.SharedKeys.v36934,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 125), mark76, mark125, template208, [
       (EN.Certificate.SharedKeys.v26951, maskMove218), (EN.Certificate.SharedKeys.v36940,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), mark76, mark126, template208, [
       (EN.Certificate.SharedKeys.v26943, maskMove218), (EN.Certificate.SharedKeys.v36925,
       maskMove735)]⟩,
     ⟨(blockIndex 76), (blockIndex 127), mark76, mark127, template208, [
       (EN.Certificate.SharedKeys.v26958, maskMove218), (EN.Certificate.SharedKeys.v36946,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 128), mark76, mark128, template208, [
       (EN.Certificate.SharedKeys.v26964, maskMove218), (EN.Certificate.SharedKeys.v36952,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 129), mark76, mark129, template208, [
       (EN.Certificate.SharedKeys.v26969, maskMove218), (EN.Certificate.SharedKeys.v36946,
       maskMove735)]⟩,
     ⟨(blockIndex 76), (blockIndex 130), mark76, mark130, template208, [
       (EN.Certificate.SharedKeys.v26974, maskMove218), (EN.Certificate.SharedKeys.v36956,
       maskMove734)]⟩,
     ⟨(blockIndex 76), (blockIndex 131), mark76, mark131, template208, [
       (EN.Certificate.SharedKeys.v26976, maskMove218), (EN.Certificate.SharedKeys.v36956,
       maskMove735)]⟩] (by checked_rfl)

end Representatives6304

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0015 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6336


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 140), mark76, mark140, template209, [
      (EN.Certificate.SharedKeys.v26496, maskMove258), (EN.Certificate.SharedKeys.v36860,
      maskMove768)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), mark76, mark141, template210, [
       (EN.Certificate.SharedKeys.v26926, maskMove260), (EN.Certificate.SharedKeys.v36927,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), mark76, mark142, template210, [
       (EN.Certificate.SharedKeys.v26915, maskMove260), (EN.Certificate.SharedKeys.v36917,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), mark76, mark143, template210, [
       (EN.Certificate.SharedKeys.v26936, maskMove260), (EN.Certificate.SharedKeys.v36936,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), mark76, mark144, template210, [
       (EN.Certificate.SharedKeys.v26953, maskMove260), (EN.Certificate.SharedKeys.v36942,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), mark76, mark145, template210, [
       (EN.Certificate.SharedKeys.v26945, maskMove260), (EN.Certificate.SharedKeys.v36929,
       maskMove771)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), mark76, mark146, template210, [
       (EN.Certificate.SharedKeys.v26960, maskMove260), (EN.Certificate.SharedKeys.v36948,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), mark76, mark147, template210, [
       (EN.Certificate.SharedKeys.v26978, maskMove260), (EN.Certificate.SharedKeys.v36959,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), mark76, mark148, template210, [
       (EN.Certificate.SharedKeys.v26966, maskMove260), (EN.Certificate.SharedKeys.v36954,
       maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), mark76, mark149, template210, [
       (EN.Certificate.SharedKeys.v26971, maskMove260), (EN.Certificate.SharedKeys.v36950,
       maskMove771)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), mark76, mark150, template210, [
       (EN.Certificate.SharedKeys.v26981, maskMove260), (EN.Certificate.SharedKeys.v36961,
       maskMove771)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), mark76, mark151, template211, [
       (EN.Certificate.SharedKeys.v28968, maskMove263), (EN.Certificate.SharedKeys.v37931,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), mark76, mark152, template211, [
       (EN.Certificate.SharedKeys.v28972, maskMove264), (EN.Certificate.SharedKeys.v37934,
       maskMove777)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), mark76, mark153, template211, [
       (EN.Certificate.SharedKeys.v28994, maskMove263), (EN.Certificate.SharedKeys.v37942,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), mark76, mark154, template211, [
       (EN.Certificate.SharedKeys.v28995, maskMove263), (EN.Certificate.SharedKeys.v37949,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), mark76, mark155, template211, [
       (EN.Certificate.SharedKeys.v28961, maskMove263), (EN.Certificate.SharedKeys.v37955,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), mark76, mark156, template211, [
       (EN.Certificate.SharedKeys.v28978, maskMove263), (EN.Certificate.SharedKeys.v37967,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), mark76, mark157, template211, [
       (EN.Certificate.SharedKeys.v28986, maskMove263), (EN.Certificate.SharedKeys.v37960,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), mark76, mark158, template211, [
       (EN.Certificate.SharedKeys.v28981, maskMove264), (EN.Certificate.SharedKeys.v37969,
       maskMove777)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), mark76, mark159, template211, [
       (EN.Certificate.SharedKeys.v28988, maskMove264), (EN.Certificate.SharedKeys.v37963,
       maskMove777)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), mark76, mark160, template211, [
       (EN.Certificate.SharedKeys.v28996, maskMove263), (EN.Certificate.SharedKeys.v37974,
       maskMove776)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), mark76, mark161, template212, [
       (EN.Certificate.SharedKeys.v30833, maskMove267), (EN.Certificate.SharedKeys.v37985,
       maskMove782)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), mark76, mark162, template212, [
       (EN.Certificate.SharedKeys.v30835, maskMove269), (EN.Certificate.SharedKeys.v37988,
       maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), mark76, mark163, template212, [
       (EN.Certificate.SharedKeys.v30843, maskMove267), (EN.Certificate.SharedKeys.v37993,
       maskMove782)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), mark76, mark164, template212, [
       (EN.Certificate.SharedKeys.v30848, maskMove267), (EN.Certificate.SharedKeys.v37997,
       maskMove782)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), mark76, mark165, template212, [
       (EN.Certificate.SharedKeys.v30843, maskMove268), (EN.Certificate.SharedKeys.v37988,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), mark76, mark166, template212, [
       (EN.Certificate.SharedKeys.v30852, maskMove267), (EN.Certificate.SharedKeys.v38001,
       maskMove782)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), mark76, mark167, template212, [
       (EN.Certificate.SharedKeys.v30856, maskMove267), (EN.Certificate.SharedKeys.v38005,
       maskMove782)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), mark76, mark168, template212, [
       (EN.Certificate.SharedKeys.v30856, maskMove268), (EN.Certificate.SharedKeys.v38001,
       maskMove783)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), mark76, mark169, template212, [
       (EN.Certificate.SharedKeys.v30859, maskMove269), (EN.Certificate.SharedKeys.v38007,
       maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), mark76, mark170, template212, [
       (EN.Certificate.SharedKeys.v30859, maskMove270), (EN.Certificate.SharedKeys.v38003,
       maskMove786)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), mark76, mark171, template212, [
       (EN.Certificate.SharedKeys.v30863, maskMove267), (EN.Certificate.SharedKeys.v38007,
       maskMove785)]⟩] (by checked_rfl)

end Representatives6336

namespace Representatives6368


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 172), mark76, mark172, template213, [
      (EN.Certificate.SharedKeys.v08950, maskMove29)]⟩,
     ⟨(blockIndex 76), (blockIndex 173), mark76, mark173, template214, [
       (EN.Certificate.SharedKeys.v28110, maskMove312), (EN.Certificate.SharedKeys.v38360,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), mark76, mark174, template213, [
       (EN.Certificate.SharedKeys.v08964, maskMove30)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), mark76, mark175, template214, [
       (EN.Certificate.SharedKeys.v28113, maskMove313), (EN.Certificate.SharedKeys.v38362,
       maskMove848)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), mark76, mark176, template213, [
       (EN.Certificate.SharedKeys.v08996, maskMove29)]⟩,
     ⟨(blockIndex 76), (blockIndex 177), mark76, mark177, template214, [
       (EN.Certificate.SharedKeys.v28128, maskMove312), (EN.Certificate.SharedKeys.v38369,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), mark76, mark178, template213, [
       (EN.Certificate.SharedKeys.v09022, maskMove29)]⟩,
     ⟨(blockIndex 76), (blockIndex 179), mark76, mark179, template214, [
       (EN.Certificate.SharedKeys.v28126, maskMove312), (EN.Certificate.SharedKeys.v38375,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), mark76, mark180, template213, [
       (EN.Certificate.SharedKeys.v09042, maskMove29)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), mark76, mark181, template214, [
       (EN.Certificate.SharedKeys.v28104, maskMove312), (EN.Certificate.SharedKeys.v38387,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), mark76, mark182, template213, [
       (EN.Certificate.SharedKeys.v09056, maskMove29)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), mark76, mark183, template214, [
       (EN.Certificate.SharedKeys.v28118, maskMove312), (EN.Certificate.SharedKeys.v38390,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), mark76, mark184, template213, [
       (EN.Certificate.SharedKeys.v09069, maskMove30)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), mark76, mark185, template214, [
       (EN.Certificate.SharedKeys.v28120, maskMove313), (EN.Certificate.SharedKeys.v38392,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), mark76, mark186, template214, [
       (EN.Certificate.SharedKeys.v28127, maskMove312), (EN.Certificate.SharedKeys.v38384,
       maskMove847)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), mark76, mark187, template215, [
       (EN.Certificate.SharedKeys.v32561, maskMove318), (EN.Certificate.SharedKeys.v38411,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), mark76, mark188, template215, [
       (EN.Certificate.SharedKeys.v32564, maskMove320), (EN.Certificate.SharedKeys.v38413,
       maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), mark76, mark189, template215, [
       (EN.Certificate.SharedKeys.v32578, maskMove318), (EN.Certificate.SharedKeys.v38420,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), mark76, mark190, template215, [
       (EN.Certificate.SharedKeys.v32577, maskMove318), (EN.Certificate.SharedKeys.v38426,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), mark76, mark191, template215, [
       (EN.Certificate.SharedKeys.v32577, maskMove319), (EN.Certificate.SharedKeys.v38402,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), mark76, mark192, template215, [
       (EN.Certificate.SharedKeys.v32555, maskMove318), (EN.Certificate.SharedKeys.v38438,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), mark76, mark193, template215, [
       (EN.Certificate.SharedKeys.v32569, maskMove318), (EN.Certificate.SharedKeys.v38441,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), mark76, mark194, template215, [
       (EN.Certificate.SharedKeys.v32571, maskMove320), (EN.Certificate.SharedKeys.v38443,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), mark76, mark195, template215, [
       (EN.Certificate.SharedKeys.v32579, maskMove318), (EN.Certificate.SharedKeys.v38435,
       maskMove851)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), mark76, mark196, template216, [
       (EN.Certificate.SharedKeys.v28723, maskMove327), (EN.Certificate.SharedKeys.v38962,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), mark76, mark197, template216, [
       (EN.Certificate.SharedKeys.v28748, maskMove327), (EN.Certificate.SharedKeys.v38973,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), mark76, mark198, template216, [
       (EN.Certificate.SharedKeys.v28753, maskMove327), (EN.Certificate.SharedKeys.v38983,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), mark76, mark199, template216, [
       (EN.Certificate.SharedKeys.v28751, maskMove327), (EN.Certificate.SharedKeys.v38992,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), mark76, mark200, template216, [
       (EN.Certificate.SharedKeys.v28713, maskMove327), (EN.Certificate.SharedKeys.v39018,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), mark76, mark201, template216, [
       (EN.Certificate.SharedKeys.v28732, maskMove327), (EN.Certificate.SharedKeys.v39023,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), mark76, mark202, template216, [
       (EN.Certificate.SharedKeys.v28740, maskMove327), (EN.Certificate.SharedKeys.v39000,
       maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), mark76, mark203, template216, [
       (EN.Certificate.SharedKeys.v28749, maskMove327), (EN.Certificate.SharedKeys.v39025,
       maskMove855)]⟩] (by checked_rfl)

end Representatives6368

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6400


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 204), mark76, mark204, template216, [
      (EN.Certificate.SharedKeys.v28752, maskMove327), (EN.Certificate.SharedKeys.v39013,
      maskMove855)]⟩,
     ⟨(blockIndex 76), (blockIndex 205), mark76, mark205, template217, [
       (EN.Certificate.SharedKeys.v32789, maskMove332), (EN.Certificate.SharedKeys.v39053,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), mark76, mark206, template217, [
       (EN.Certificate.SharedKeys.v32817, maskMove332), (EN.Certificate.SharedKeys.v39064,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), mark76, mark207, template217, [
       (EN.Certificate.SharedKeys.v32822, maskMove332), (EN.Certificate.SharedKeys.v39074,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), mark76, mark208, template217, [
       (EN.Certificate.SharedKeys.v32821, maskMove332), (EN.Certificate.SharedKeys.v39083,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), mark76, mark209, template217, [
       (EN.Certificate.SharedKeys.v32820, maskMove332), (EN.Certificate.SharedKeys.v39041,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), mark76, mark210, template217, [
       (EN.Certificate.SharedKeys.v32778, maskMove332), (EN.Certificate.SharedKeys.v39109,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), mark76, mark211, template217, [
       (EN.Certificate.SharedKeys.v32808, maskMove332), (EN.Certificate.SharedKeys.v39114,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), mark76, mark212, template217, [
       (EN.Certificate.SharedKeys.v32799, maskMove332), (EN.Certificate.SharedKeys.v39091,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), mark76, mark213, template217, [
       (EN.Certificate.SharedKeys.v32818, maskMove332), (EN.Certificate.SharedKeys.v39116,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), mark76, mark214, template217, [
       (EN.Certificate.SharedKeys.v32823, maskMove332), (EN.Certificate.SharedKeys.v39104,
       maskMove857)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), mark76, mark215, template218, [
       (EN.Certificate.SharedKeys.v28756, maskMove348), (EN.Certificate.SharedKeys.v38975,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), mark76, mark216, template218, [
       (EN.Certificate.SharedKeys.v28726, maskMove348), (EN.Certificate.SharedKeys.v38964,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), mark76, mark217, template218, [
       (EN.Certificate.SharedKeys.v28768, maskMove348), (EN.Certificate.SharedKeys.v38985,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), mark76, mark218, template218, [
       (EN.Certificate.SharedKeys.v28766, maskMove348), (EN.Certificate.SharedKeys.v38994,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), mark76, mark219, template218, [
       (EN.Certificate.SharedKeys.v28716, maskMove348), (EN.Certificate.SharedKeys.v39020,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), mark76, mark220, template218, [
       (EN.Certificate.SharedKeys.v28761, maskMove348), (EN.Certificate.SharedKeys.v39030,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), mark76, mark221, template218, [
       (EN.Certificate.SharedKeys.v28735, maskMove348), (EN.Certificate.SharedKeys.v39027,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), mark76, mark222, template218, [
       (EN.Certificate.SharedKeys.v28743, maskMove348), (EN.Certificate.SharedKeys.v39002,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), mark76, mark223, template218, [
       (EN.Certificate.SharedKeys.v28767, maskMove348), (EN.Certificate.SharedKeys.v39015,
       maskMove875)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), mark76, mark224, template219, [
       (EN.Certificate.SharedKeys.v32826, maskMove353), (EN.Certificate.SharedKeys.v39066,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), mark76, mark225, template219, [
       (EN.Certificate.SharedKeys.v32792, maskMove353), (EN.Certificate.SharedKeys.v39055,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), mark76, mark226, template219, [
       (EN.Certificate.SharedKeys.v32840, maskMove353), (EN.Certificate.SharedKeys.v39076,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), mark76, mark227, template219, [
       (EN.Certificate.SharedKeys.v32839, maskMove353), (EN.Certificate.SharedKeys.v39085,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 228), mark76, mark228, template219, [
       (EN.Certificate.SharedKeys.v32838, maskMove353), (EN.Certificate.SharedKeys.v39043,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 229), mark76, mark229, template219, [
       (EN.Certificate.SharedKeys.v32781, maskMove353), (EN.Certificate.SharedKeys.v39111,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 230), mark76, mark230, template219, [
       (EN.Certificate.SharedKeys.v32832, maskMove353), (EN.Certificate.SharedKeys.v39121,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 231), mark76, mark231, template219, [
       (EN.Certificate.SharedKeys.v32811, maskMove353), (EN.Certificate.SharedKeys.v39118,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 232), mark76, mark232, template219, [
       (EN.Certificate.SharedKeys.v32802, maskMove353), (EN.Certificate.SharedKeys.v39093,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 233), mark76, mark233, template219, [
       (EN.Certificate.SharedKeys.v32841, maskMove353), (EN.Certificate.SharedKeys.v39106,
       maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 234), mark76, mark234, template220, [
       (EN.Certificate.SharedKeys.v29953, maskMove356), (EN.Certificate.SharedKeys.v39833,
       maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 235), mark76, mark235, template220, [
       (EN.Certificate.SharedKeys.v29957, maskMove357), (EN.Certificate.SharedKeys.v39835,
       maskMove880)]⟩] (by checked_rfl)

end Representatives6400

namespace Representatives6432


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 236), mark76, mark236, template220, [
      (EN.Certificate.SharedKeys.v29980, maskMove356), (EN.Certificate.SharedKeys.v39842,
      maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 237), mark76, mark237, template220, [
       (EN.Certificate.SharedKeys.v29979, maskMove356), (EN.Certificate.SharedKeys.v39847,
       maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 238), mark76, mark238, template220, [
       (EN.Certificate.SharedKeys.v29946, maskMove356), (EN.Certificate.SharedKeys.v39850,
       maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 239), mark76, mark239, template220, [
       (EN.Certificate.SharedKeys.v29971, maskMove356), (EN.Certificate.SharedKeys.v39852,
       maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 240), mark76, mark240, template220, [
       (EN.Certificate.SharedKeys.v29963, maskMove356), (EN.Certificate.SharedKeys.v39834,
       maskMove881)]⟩,
     ⟨(blockIndex 76), (blockIndex 241), mark76, mark241, template220, [
       (EN.Certificate.SharedKeys.v29973, maskMove357), (EN.Certificate.SharedKeys.v39854,
       maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 242), mark76, mark242, template220, [
       (EN.Certificate.SharedKeys.v29966, maskMove357), (EN.Certificate.SharedKeys.v39836,
       maskMove882)]⟩,
     ⟨(blockIndex 76), (blockIndex 243), mark76, mark243, template220, [
       (EN.Certificate.SharedKeys.v29981, maskMove356), (EN.Certificate.SharedKeys.v39848,
       maskMove881)]⟩,
     ⟨(blockIndex 76), (blockIndex 244), mark76, mark244, template221, [
       (EN.Certificate.SharedKeys.v33889, maskMove362), (EN.Certificate.SharedKeys.v39870,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 245), mark76, mark245, template221, [
       (EN.Certificate.SharedKeys.v33893, maskMove363), (EN.Certificate.SharedKeys.v39872,
       maskMove886)]⟩,
     ⟨(blockIndex 76), (blockIndex 246), mark76, mark246, template221, [
       (EN.Certificate.SharedKeys.v33920, maskMove362), (EN.Certificate.SharedKeys.v39879,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 247), mark76, mark247, template221, [
       (EN.Certificate.SharedKeys.v33919, maskMove362), (EN.Certificate.SharedKeys.v39884,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 248), mark76, mark248, template221, [
       (EN.Certificate.SharedKeys.v33918, maskMove362), (EN.Certificate.SharedKeys.v39860,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 249), mark76, mark249, template221, [
       (EN.Certificate.SharedKeys.v33881, maskMove362), (EN.Certificate.SharedKeys.v39887,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 250), mark76, mark250, template221, [
       (EN.Certificate.SharedKeys.v33909, maskMove362), (EN.Certificate.SharedKeys.v39889,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 251), mark76, mark251, template221, [
       (EN.Certificate.SharedKeys.v33900, maskMove362), (EN.Certificate.SharedKeys.v39871,
       maskMove887)]⟩,
     ⟨(blockIndex 76), (blockIndex 252), mark76, mark252, template221, [
       (EN.Certificate.SharedKeys.v33911, maskMove363), (EN.Certificate.SharedKeys.v39891,
       maskMove885)]⟩,
     ⟨(blockIndex 76), (blockIndex 253), mark76, mark253, template221, [
       (EN.Certificate.SharedKeys.v33903, maskMove363), (EN.Certificate.SharedKeys.v39873,
       maskMove888)]⟩,
     ⟨(blockIndex 76), (blockIndex 254), mark76, mark254, template221, [
       (EN.Certificate.SharedKeys.v33921, maskMove362), (EN.Certificate.SharedKeys.v39885,
       maskMove887)]⟩,
     ⟨(blockIndex 76), (blockIndex 255), mark76, mark255, template222, [
       (EN.Certificate.SharedKeys.v37017, maskMove442), (EN.Certificate.SharedKeys.v39922,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 256), mark76, mark256, template222, [
       (EN.Certificate.SharedKeys.v37020, maskMove443), (EN.Certificate.SharedKeys.v39924,
       maskMove958)]⟩,
     ⟨(blockIndex 76), (blockIndex 257), mark76, mark257, template222, [
       (EN.Certificate.SharedKeys.v37027, maskMove442), (EN.Certificate.SharedKeys.v39929,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 258), mark76, mark258, template222, [
       (EN.Certificate.SharedKeys.v37028, maskMove442), (EN.Certificate.SharedKeys.v39933,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 259), mark76, mark259, template222, [
       (EN.Certificate.SharedKeys.v37011, maskMove442), (EN.Certificate.SharedKeys.v39936,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 260), mark76, mark260, template222, [
       (EN.Certificate.SharedKeys.v37017, maskMove444), (EN.Certificate.SharedKeys.v39938,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 261), mark76, mark261, template222, [
       (EN.Certificate.SharedKeys.v37020, maskMove445), (EN.Certificate.SharedKeys.v39940,
       maskMove958)]⟩,
     ⟨(blockIndex 76), (blockIndex 262), mark76, mark262, template222, [
       (EN.Certificate.SharedKeys.v37028, maskMove444), (EN.Certificate.SharedKeys.v39900,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 263), mark76, mark263, template222, [
       (EN.Certificate.SharedKeys.v37029, maskMove442), (EN.Certificate.SharedKeys.v39915,
       maskMove957)]⟩,
     ⟨(blockIndex 76), (blockIndex 264), mark76, mark264, template223, [
       (EN.Certificate.SharedKeys.v38199, maskMove448), (EN.Certificate.SharedKeys.v39983,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 265), mark76, mark265, template223, [
       (EN.Certificate.SharedKeys.v38201, maskMove449), (EN.Certificate.SharedKeys.v39985,
       maskMove964)]⟩,
     ⟨(blockIndex 76), (blockIndex 266), mark76, mark266, template223, [
       (EN.Certificate.SharedKeys.v38208, maskMove448), (EN.Certificate.SharedKeys.v39990,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 267), mark76, mark267, template223, [
       (EN.Certificate.SharedKeys.v38214, maskMove448), (EN.Certificate.SharedKeys.v39994,
       maskMove963)]⟩] (by checked_rfl)

end Representatives6432

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6464


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 268), mark76, mark268, template223, [
      (EN.Certificate.SharedKeys.v38190, maskMove448), (EN.Certificate.SharedKeys.v39952,
      maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 269), mark76, mark269, template223, [
       (EN.Certificate.SharedKeys.v38226, maskMove448), (EN.Certificate.SharedKeys.v39997,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 270), mark76, mark270, template223, [
       (EN.Certificate.SharedKeys.v38228, maskMove448), (EN.Certificate.SharedKeys.v39999,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 271), mark76, mark271, template223, [
       (EN.Certificate.SharedKeys.v38230, maskMove449), (EN.Certificate.SharedKeys.v40001,
       maskMove964)]⟩,
     ⟨(blockIndex 76), (blockIndex 272), mark76, mark272, template223, [
       (EN.Certificate.SharedKeys.v38219, maskMove448), (EN.Certificate.SharedKeys.v39961,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 273), mark76, mark273, template223, [
       (EN.Certificate.SharedKeys.v38223, maskMove448), (EN.Certificate.SharedKeys.v39976,
       maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 274), mark76, mark274, template224, [
       (EN.Certificate.SharedKeys.v37142, maskMove452), (EN.Certificate.SharedKeys.v40056,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 275), mark76, mark275, template224, [
       (EN.Certificate.SharedKeys.v37170, maskMove452), (EN.Certificate.SharedKeys.v40064,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 276), mark76, mark276, template224, [
       (EN.Certificate.SharedKeys.v37173, maskMove452), (EN.Certificate.SharedKeys.v40071,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 277), mark76, mark277, template224, [
       (EN.Certificate.SharedKeys.v37174, maskMove452), (EN.Certificate.SharedKeys.v40077,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 278), mark76, mark278, template224, [
       (EN.Certificate.SharedKeys.v37131, maskMove452), (EN.Certificate.SharedKeys.v40082,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 279), mark76, mark279, template224, [
       (EN.Certificate.SharedKeys.v37161, maskMove452), (EN.Certificate.SharedKeys.v40086,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 280), mark76, mark280, template224, [
       (EN.Certificate.SharedKeys.v37152, maskMove452), (EN.Certificate.SharedKeys.v40014,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 281), mark76, mark281, template224, [
       (EN.Certificate.SharedKeys.v37171, maskMove452), (EN.Certificate.SharedKeys.v40090,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 282), mark76, mark282, template224, [
       (EN.Certificate.SharedKeys.v37175, maskMove452), (EN.Certificate.SharedKeys.v40026,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 283), mark76, mark283, template224, [
       (EN.Certificate.SharedKeys.v37176, maskMove452), (EN.Certificate.SharedKeys.v40047,
       maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 284), mark76, mark284, template225, [
       (EN.Certificate.SharedKeys.v38763, maskMove455), (EN.Certificate.SharedKeys.v40161,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 285), mark76, mark285, template225, [
       (EN.Certificate.SharedKeys.v38773, maskMove454), (EN.Certificate.SharedKeys.v40169,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 286), mark76, mark286, template225, [
       (EN.Certificate.SharedKeys.v38781, maskMove454), (EN.Certificate.SharedKeys.v40176,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 287), mark76, mark287, template225, [
       (EN.Certificate.SharedKeys.v38787, maskMove455), (EN.Certificate.SharedKeys.v40182,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 288), mark76, mark288, template225, [
       (EN.Certificate.SharedKeys.v38757, maskMove454), (EN.Certificate.SharedKeys.v40106,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 289), mark76, mark289, template225, [
       (EN.Certificate.SharedKeys.v38751, maskMove455), (EN.Certificate.SharedKeys.v40187,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 290), mark76, mark290, template225, [
       (EN.Certificate.SharedKeys.v38777, maskMove455), (EN.Certificate.SharedKeys.v40191,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 291), mark76, mark291, template225, [
       (EN.Certificate.SharedKeys.v38768, maskMove455), (EN.Certificate.SharedKeys.v40119,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 292), mark76, mark292, template225, [
       (EN.Certificate.SharedKeys.v38785, maskMove455), (EN.Certificate.SharedKeys.v40195,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 293), mark76, mark293, template225, [
       (EN.Certificate.SharedKeys.v38788, maskMove455), (EN.Certificate.SharedKeys.v40131,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 294), mark76, mark294, template225, [
       (EN.Certificate.SharedKeys.v38789, maskMove455), (EN.Certificate.SharedKeys.v40152,
       maskMove972)]⟩,
     ⟨(blockIndex 76), (blockIndex 295), mark76, mark295, template226, [
       (EN.Certificate.SharedKeys.v37179, maskMove483), (EN.Certificate.SharedKeys.v40066,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 296), mark76, mark296, template226, [
       (EN.Certificate.SharedKeys.v37145, maskMove483), (EN.Certificate.SharedKeys.v40058,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 297), mark76, mark297, template226, [
       (EN.Certificate.SharedKeys.v37191, maskMove483), (EN.Certificate.SharedKeys.v40073,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 298), mark76, mark298, template226, [
       (EN.Certificate.SharedKeys.v37192, maskMove483), (EN.Certificate.SharedKeys.v40079,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 299), mark76, mark299, template226, [
       (EN.Certificate.SharedKeys.v37134, maskMove483), (EN.Certificate.SharedKeys.v40084,
       maskMove1013)]⟩] (by checked_rfl)

end Representatives6464

namespace Representatives6496


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 300), mark76, mark300, template226, [
      (EN.Certificate.SharedKeys.v37185, maskMove483), (EN.Certificate.SharedKeys.v40093,
      maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 301), mark76, mark301, template226, [
       (EN.Certificate.SharedKeys.v37164, maskMove483), (EN.Certificate.SharedKeys.v40088,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 302), mark76, mark302, template226, [
       (EN.Certificate.SharedKeys.v37155, maskMove483), (EN.Certificate.SharedKeys.v40016,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 303), mark76, mark303, template226, [
       (EN.Certificate.SharedKeys.v37193, maskMove483), (EN.Certificate.SharedKeys.v40028,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 304), mark76, mark304, template226, [
       (EN.Certificate.SharedKeys.v37194, maskMove483), (EN.Certificate.SharedKeys.v40049,
       maskMove1013)]⟩,
     ⟨(blockIndex 76), (blockIndex 305), mark76, mark305, template227, [
       (EN.Certificate.SharedKeys.v38775, maskMove485), (EN.Certificate.SharedKeys.v40171,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 306), mark76, mark306, template227, [
       (EN.Certificate.SharedKeys.v38765, maskMove486), (EN.Certificate.SharedKeys.v40163,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 307), mark76, mark307, template227, [
       (EN.Certificate.SharedKeys.v38783, maskMove485), (EN.Certificate.SharedKeys.v40178,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 308), mark76, mark308, template227, [
       (EN.Certificate.SharedKeys.v38789, maskMove485), (EN.Certificate.SharedKeys.v40184,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 309), mark76, mark309, template227, [
       (EN.Certificate.SharedKeys.v38759, maskMove485), (EN.Certificate.SharedKeys.v40108,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 310), mark76, mark310, template227, [
       (EN.Certificate.SharedKeys.v38754, maskMove486), (EN.Certificate.SharedKeys.v40189,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 311), mark76, mark311, template227, [
       (EN.Certificate.SharedKeys.v38791, maskMove486), (EN.Certificate.SharedKeys.v40198,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 312), mark76, mark312, template227, [
       (EN.Certificate.SharedKeys.v38779, maskMove486), (EN.Certificate.SharedKeys.v40193,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 313), mark76, mark313, template227, [
       (EN.Certificate.SharedKeys.v38771, maskMove486), (EN.Certificate.SharedKeys.v40121,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 314), mark76, mark314, template227, [
       (EN.Certificate.SharedKeys.v38793, maskMove485), (EN.Certificate.SharedKeys.v40133,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 315), mark76, mark315, template227, [
       (EN.Certificate.SharedKeys.v38795, maskMove486), (EN.Certificate.SharedKeys.v40154,
       maskMove1016)]⟩,
     ⟨(blockIndex 76), (blockIndex 316), mark76, mark316, template228, [
       (EN.Certificate.SharedKeys.v37520, maskMove488), (EN.Certificate.SharedKeys.v40244,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 317), mark76, mark317, template228, [
       (EN.Certificate.SharedKeys.v37524, maskMove489), (EN.Certificate.SharedKeys.v40246,
       maskMove1020)]⟩,
     ⟨(blockIndex 76), (blockIndex 318), mark76, mark318, template228, [
       (EN.Certificate.SharedKeys.v37537, maskMove488), (EN.Certificate.SharedKeys.v40251,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 319), mark76, mark319, template228, [
       (EN.Certificate.SharedKeys.v37538, maskMove488), (EN.Certificate.SharedKeys.v40255,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 320), mark76, mark320, template228, [
       (EN.Certificate.SharedKeys.v37514, maskMove488), (EN.Certificate.SharedKeys.v40258,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 321), mark76, mark321, template228, [
       (EN.Certificate.SharedKeys.v37530, maskMove488), (EN.Certificate.SharedKeys.v40260,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 322), mark76, mark322, template228, [
       (EN.Certificate.SharedKeys.v37520, maskMove490), (EN.Certificate.SharedKeys.v40211,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 323), mark76, mark323, template228, [
       (EN.Certificate.SharedKeys.v37532, maskMove489), (EN.Certificate.SharedKeys.v40262,
       maskMove1020)]⟩,
     ⟨(blockIndex 76), (blockIndex 324), mark76, mark324, template228, [
       (EN.Certificate.SharedKeys.v37524, maskMove491), (EN.Certificate.SharedKeys.v40213,
       maskMove1020)]⟩,
     ⟨(blockIndex 76), (blockIndex 325), mark76, mark325, template228, [
       (EN.Certificate.SharedKeys.v37537, maskMove490), (EN.Certificate.SharedKeys.v40222,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 326), mark76, mark326, template228, [
       (EN.Certificate.SharedKeys.v37538, maskMove490), (EN.Certificate.SharedKeys.v40237,
       maskMove1019)]⟩,
     ⟨(blockIndex 76), (blockIndex 327), mark76, mark327, template229, [
       (EN.Certificate.SharedKeys.v39811, maskMove496), (EN.Certificate.SharedKeys.v40320,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 328), mark76, mark328, template229, [
       (EN.Certificate.SharedKeys.v39814, maskMove497), (EN.Certificate.SharedKeys.v40322,
       maskMove1030)]⟩,
     ⟨(blockIndex 76), (blockIndex 329), mark76, mark329, template229, [
       (EN.Certificate.SharedKeys.v39820, maskMove494), (EN.Certificate.SharedKeys.v40327,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 330), mark76, mark330, template229, [
       (EN.Certificate.SharedKeys.v39823, maskMove496), (EN.Certificate.SharedKeys.v40331,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 331), mark76, mark331, template229, [
       (EN.Certificate.SharedKeys.v39807, maskMove494), (EN.Certificate.SharedKeys.v40275,
       maskMove1029)]⟩] (by checked_rfl)

end Representatives6496

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6528


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 332), mark76, mark332, template229, [
      (EN.Certificate.SharedKeys.v39804, maskMove496), (EN.Certificate.SharedKeys.v40334,
      maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 333), mark76, mark333, template229, [
       (EN.Certificate.SharedKeys.v39816, maskMove496), (EN.Certificate.SharedKeys.v40336,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 334), mark76, mark334, template229, [
       (EN.Certificate.SharedKeys.v39811, maskMove498), (EN.Certificate.SharedKeys.v40287,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 335), mark76, mark335, template229, [
       (EN.Certificate.SharedKeys.v39818, maskMove497), (EN.Certificate.SharedKeys.v40338,
       maskMove1030)]⟩,
     ⟨(blockIndex 76), (blockIndex 336), mark76, mark336, template229, [
       (EN.Certificate.SharedKeys.v39814, maskMove499), (EN.Certificate.SharedKeys.v40289,
       maskMove1030)]⟩,
     ⟨(blockIndex 76), (blockIndex 337), mark76, mark337, template229, [
       (EN.Certificate.SharedKeys.v39820, maskMove495), (EN.Certificate.SharedKeys.v40298,
       maskMove1029)]⟩,
     ⟨(blockIndex 76), (blockIndex 338), mark76, mark338, template229, [
       (EN.Certificate.SharedKeys.v39823, maskMove498), (EN.Certificate.SharedKeys.v40313,
       maskMove1029)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template230, [
       (EN.Certificate.SharedKeys.v21068, maskMove188), (EN.Certificate.SharedKeys.v31246,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), mark79, mark80, template230, [
       (EN.Certificate.SharedKeys.v21069, maskMove188), (EN.Certificate.SharedKeys.v31247,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), mark79, mark81, template230, [
       (EN.Certificate.SharedKeys.v21070, maskMove188), (EN.Certificate.SharedKeys.v31249,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), mark79, mark82, template230, [
       (EN.Certificate.SharedKeys.v21071, maskMove188), (EN.Certificate.SharedKeys.v31250,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template230, [
       (EN.Certificate.SharedKeys.v21070, maskMove191), (EN.Certificate.SharedKeys.v31248,
       maskMove714)]⟩,
     ⟨(blockIndex 79), (blockIndex 84), mark79, mark84, template230, [
       (EN.Certificate.SharedKeys.v21072, maskMove188), (EN.Certificate.SharedKeys.v31251,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), mark79, mark85, template230, [
       (EN.Certificate.SharedKeys.v21073, maskMove188), (EN.Certificate.SharedKeys.v31253,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 86), mark79, mark86, template230, [
       (EN.Certificate.SharedKeys.v21073, maskMove191), (EN.Certificate.SharedKeys.v31252,
       maskMove714)]⟩,
     ⟨(blockIndex 79), (blockIndex 87), mark79, mark87, template230, [
       (EN.Certificate.SharedKeys.v21074, maskMove188), (EN.Certificate.SharedKeys.v31255,
       maskMove713)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template230, [
       (EN.Certificate.SharedKeys.v21074, maskMove191), (EN.Certificate.SharedKeys.v31254,
       maskMove714)]⟩,
     ⟨(blockIndex 79), (blockIndex 122), mark79, mark122, template231, [
       (EN.Certificate.SharedKeys.v27239, maskMove219), (EN.Certificate.SharedKeys.v36984,
       maskMove738)]⟩,
     ⟨(blockIndex 79), (blockIndex 123), mark79, mark123, template231, [
       (EN.Certificate.SharedKeys.v27240, maskMove219), (EN.Certificate.SharedKeys.v36985,
       maskMove736)]⟩,
     ⟨(blockIndex 79), (blockIndex 124), mark79, mark124, template231, [
       (EN.Certificate.SharedKeys.v27240, maskMove220), (EN.Certificate.SharedKeys.v36985,
       maskMove738)]⟩,
     ⟨(blockIndex 79), (blockIndex 125), mark79, mark125, template231, [
       (EN.Certificate.SharedKeys.v27242, maskMove219), (EN.Certificate.SharedKeys.v36986,
       maskMove738)]⟩,
     ⟨(blockIndex 79), (blockIndex 126), mark79, mark126, template231, [
       (EN.Certificate.SharedKeys.v27241, maskMove219), (EN.Certificate.SharedKeys.v36985,
       maskMove737)]⟩,
     ⟨(blockIndex 79), (blockIndex 127), mark79, mark127, template231, [
       (EN.Certificate.SharedKeys.v27243, maskMove219), (EN.Certificate.SharedKeys.v36987,
       maskMove736)]⟩,
     ⟨(blockIndex 79), (blockIndex 128), mark79, mark128, template231, [
       (EN.Certificate.SharedKeys.v27243, maskMove220), (EN.Certificate.SharedKeys.v36987,
       maskMove738)]⟩,
     ⟨(blockIndex 79), (blockIndex 129), mark79, mark129, template231, [
       (EN.Certificate.SharedKeys.v27244, maskMove219), (EN.Certificate.SharedKeys.v36987,
       maskMove737)]⟩,
     ⟨(blockIndex 79), (blockIndex 130), mark79, mark130, template231, [
       (EN.Certificate.SharedKeys.v27245, maskMove219), (EN.Certificate.SharedKeys.v36988,
       maskMove738)]⟩,
     ⟨(blockIndex 79), (blockIndex 131), mark79, mark131, template231, [
       (EN.Certificate.SharedKeys.v27246, maskMove220), (EN.Certificate.SharedKeys.v36988,
       maskMove740)]⟩,
     ⟨(blockIndex 79), (blockIndex 141), mark79, mark141, template232, [
       (EN.Certificate.SharedKeys.v27247, maskMove261), (EN.Certificate.SharedKeys.v36989,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), mark79, mark143, template232, [
       (EN.Certificate.SharedKeys.v27248, maskMove261), (EN.Certificate.SharedKeys.v36991,
       maskMove774)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), mark79, mark144, template232, [
       (EN.Certificate.SharedKeys.v27251, maskMove261), (EN.Certificate.SharedKeys.v36992,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), mark79, mark145, template232, [
       (EN.Certificate.SharedKeys.v27249, maskMove261), (EN.Certificate.SharedKeys.v36990,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), mark79, mark146, template232, [
       (EN.Certificate.SharedKeys.v27252, maskMove261), (EN.Certificate.SharedKeys.v36993,
       maskMove772)]⟩] (by checked_rfl)

end Representatives6528

namespace Representatives6560


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 147), mark79, mark147, template232, [
      (EN.Certificate.SharedKeys.v27256, maskMove261), (EN.Certificate.SharedKeys.v36996,
      maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), mark79, mark148, template232, [
       (EN.Certificate.SharedKeys.v27253, maskMove261), (EN.Certificate.SharedKeys.v36995,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), mark79, mark149, template232, [
       (EN.Certificate.SharedKeys.v27254, maskMove261), (EN.Certificate.SharedKeys.v36994,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), mark79, mark150, template232, [
       (EN.Certificate.SharedKeys.v27258, maskMove261), (EN.Certificate.SharedKeys.v36997,
       maskMove772)]⟩,
     ⟨(blockIndex 79), (blockIndex 151), mark79, mark151, template233, [
       (EN.Certificate.SharedKeys.v31095, maskMove265), (EN.Certificate.SharedKeys.v38065,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 152), mark79, mark152, template233, [
       (EN.Certificate.SharedKeys.v31096, maskMove265), (EN.Certificate.SharedKeys.v38066,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 153), mark79, mark153, template233, [
       (EN.Certificate.SharedKeys.v31097, maskMove265), (EN.Certificate.SharedKeys.v38067,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 154), mark79, mark154, template233, [
       (EN.Certificate.SharedKeys.v31099, maskMove265), (EN.Certificate.SharedKeys.v38068,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 155), mark79, mark155, template233, [
       (EN.Certificate.SharedKeys.v31100, maskMove265), (EN.Certificate.SharedKeys.v38069,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 156), mark79, mark156, template233, [
       (EN.Certificate.SharedKeys.v31101, maskMove265), (EN.Certificate.SharedKeys.v38071,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 157), mark79, mark157, template233, [
       (EN.Certificate.SharedKeys.v31102, maskMove265), (EN.Certificate.SharedKeys.v38070,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 158), mark79, mark158, template233, [
       (EN.Certificate.SharedKeys.v31104, maskMove265), (EN.Certificate.SharedKeys.v38073,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 159), mark79, mark159, template233, [
       (EN.Certificate.SharedKeys.v31105, maskMove265), (EN.Certificate.SharedKeys.v38072,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 160), mark79, mark160, template233, [
       (EN.Certificate.SharedKeys.v31107, maskMove265), (EN.Certificate.SharedKeys.v38074,
       maskMove778)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), mark79, mark161, template234, [
       (EN.Certificate.SharedKeys.v31246, maskMove271), (EN.Certificate.SharedKeys.v38106,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 162), mark79, mark162, template234, [
       (EN.Certificate.SharedKeys.v31247, maskMove271), (EN.Certificate.SharedKeys.v38107,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), mark79, mark163, template234, [
       (EN.Certificate.SharedKeys.v31248, maskMove271), (EN.Certificate.SharedKeys.v38108,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), mark79, mark164, template234, [
       (EN.Certificate.SharedKeys.v31250, maskMove271), (EN.Certificate.SharedKeys.v38109,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), mark79, mark165, template234, [
       (EN.Certificate.SharedKeys.v31248, maskMove272), (EN.Certificate.SharedKeys.v38107,
       maskMove789)]⟩,
     ⟨(blockIndex 79), (blockIndex 166), mark79, mark166, template234, [
       (EN.Certificate.SharedKeys.v31251, maskMove271), (EN.Certificate.SharedKeys.v38110,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 167), mark79, mark167, template234, [
       (EN.Certificate.SharedKeys.v31252, maskMove271), (EN.Certificate.SharedKeys.v38111,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 168), mark79, mark168, template234, [
       (EN.Certificate.SharedKeys.v31252, maskMove272), (EN.Certificate.SharedKeys.v38110,
       maskMove789)]⟩,
     ⟨(blockIndex 79), (blockIndex 169), mark79, mark169, template234, [
       (EN.Certificate.SharedKeys.v31254, maskMove271), (EN.Certificate.SharedKeys.v38113,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), mark79, mark170, template234, [
       (EN.Certificate.SharedKeys.v31254, maskMove272), (EN.Certificate.SharedKeys.v38112,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), mark79, mark171, template234, [
       (EN.Certificate.SharedKeys.v31256, maskMove271), (EN.Certificate.SharedKeys.v38113,
       maskMove789)]⟩,
     ⟨(blockIndex 79), (blockIndex 172), mark79, mark172, template235, [
       (EN.Certificate.SharedKeys.v09359, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 173), mark79, mark173, template236, [
       (EN.Certificate.SharedKeys.v34750, maskMove314), (EN.Certificate.SharedKeys.v38610,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 174), mark79, mark174, template235, [
       (EN.Certificate.SharedKeys.v09365, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 175), mark79, mark175, template236, [
       (EN.Certificate.SharedKeys.v34751, maskMove314), (EN.Certificate.SharedKeys.v38611,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 176), mark79, mark176, template235, [
       (EN.Certificate.SharedKeys.v09370, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 177), mark79, mark177, template236, [
       (EN.Certificate.SharedKeys.v34753, maskMove314), (EN.Certificate.SharedKeys.v38613,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 178), mark79, mark178, template235, [
       (EN.Certificate.SharedKeys.v09377, maskMove31)]⟩] (by checked_rfl)

end Representatives6560

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6592


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 179), mark79, mark179, template236, [
      (EN.Certificate.SharedKeys.v34752, maskMove314), (EN.Certificate.SharedKeys.v38614,
      maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 180), mark79, mark180, template235, [
       (EN.Certificate.SharedKeys.v09383, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 181), mark79, mark181, template236, [
       (EN.Certificate.SharedKeys.v34754, maskMove314), (EN.Certificate.SharedKeys.v38617,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 182), mark79, mark182, template235, [
       (EN.Certificate.SharedKeys.v09389, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 183), mark79, mark183, template236, [
       (EN.Certificate.SharedKeys.v34755, maskMove314), (EN.Certificate.SharedKeys.v38619,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 184), mark79, mark184, template235, [
       (EN.Certificate.SharedKeys.v09396, maskMove31)]⟩,
     ⟨(blockIndex 79), (blockIndex 185), mark79, mark185, template236, [
       (EN.Certificate.SharedKeys.v34756, maskMove314), (EN.Certificate.SharedKeys.v38621,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 186), mark79, mark186, template236, [
       (EN.Certificate.SharedKeys.v34757, maskMove314), (EN.Certificate.SharedKeys.v38616,
       maskMove849)]⟩,
     ⟨(blockIndex 79), (blockIndex 187), mark79, mark187, template237, [
       (EN.Certificate.SharedKeys.v34834, maskMove321), (EN.Certificate.SharedKeys.v38671,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 188), mark79, mark188, template237, [
       (EN.Certificate.SharedKeys.v34835, maskMove321), (EN.Certificate.SharedKeys.v38672,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 189), mark79, mark189, template237, [
       (EN.Certificate.SharedKeys.v34837, maskMove321), (EN.Certificate.SharedKeys.v38674,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 190), mark79, mark190, template237, [
       (EN.Certificate.SharedKeys.v34836, maskMove321), (EN.Certificate.SharedKeys.v38675,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 191), mark79, mark191, template237, [
       (EN.Certificate.SharedKeys.v34836, maskMove322), (EN.Certificate.SharedKeys.v38662,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 192), mark79, mark192, template237, [
       (EN.Certificate.SharedKeys.v34838, maskMove321), (EN.Certificate.SharedKeys.v38678,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 193), mark79, mark193, template237, [
       (EN.Certificate.SharedKeys.v34839, maskMove321), (EN.Certificate.SharedKeys.v38680,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 194), mark79, mark194, template237, [
       (EN.Certificate.SharedKeys.v34840, maskMove321), (EN.Certificate.SharedKeys.v38682,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 195), mark79, mark195, template237, [
       (EN.Certificate.SharedKeys.v34841, maskMove321), (EN.Certificate.SharedKeys.v38677,
       maskMove853)]⟩,
     ⟨(blockIndex 79), (blockIndex 196), mark79, mark196, template238, [
       (EN.Certificate.SharedKeys.v35219, maskMove328), (EN.Certificate.SharedKeys.v39605,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 197), mark79, mark197, template238, [
       (EN.Certificate.SharedKeys.v35220, maskMove328), (EN.Certificate.SharedKeys.v39606,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 198), mark79, mark198, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove328), (EN.Certificate.SharedKeys.v39608,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 199), mark79, mark199, template238, [
       (EN.Certificate.SharedKeys.v35221, maskMove328), (EN.Certificate.SharedKeys.v39609,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 200), mark79, mark200, template238, [
       (EN.Certificate.SharedKeys.v35220, maskMove330), (EN.Certificate.SharedKeys.v39613,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 201), mark79, mark201, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove330), (EN.Certificate.SharedKeys.v39615,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 202), mark79, mark202, template238, [
       (EN.Certificate.SharedKeys.v35221, maskMove330), (EN.Certificate.SharedKeys.v39610,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 203), mark79, mark203, template238, [
       (EN.Certificate.SharedKeys.v35223, maskMove328), (EN.Certificate.SharedKeys.v39617,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 204), mark79, mark204, template238, [
       (EN.Certificate.SharedKeys.v35224, maskMove328), (EN.Certificate.SharedKeys.v39612,
       maskMove856)]⟩,
     ⟨(blockIndex 79), (blockIndex 205), mark79, mark205, template239, [
       (EN.Certificate.SharedKeys.v35394, maskMove333), (EN.Certificate.SharedKeys.v39710,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 206), mark79, mark206, template239, [
       (EN.Certificate.SharedKeys.v35395, maskMove333), (EN.Certificate.SharedKeys.v39711,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 207), mark79, mark207, template239, [
       (EN.Certificate.SharedKeys.v35398, maskMove333), (EN.Certificate.SharedKeys.v39713,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 208), mark79, mark208, template239, [
       (EN.Certificate.SharedKeys.v35397, maskMove333), (EN.Certificate.SharedKeys.v39714,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 209), mark79, mark209, template239, [
       (EN.Certificate.SharedKeys.v35396, maskMove333), (EN.Certificate.SharedKeys.v39697,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 210), mark79, mark210, template239, [
       (EN.Certificate.SharedKeys.v35399, maskMove333), (EN.Certificate.SharedKeys.v39718,
       maskMove858)]⟩] (by checked_rfl)

end Representatives6592

namespace Representatives6624


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 211), mark79, mark211, template239, [
      (EN.Certificate.SharedKeys.v35401, maskMove333), (EN.Certificate.SharedKeys.v39720,
      maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 212), mark79, mark212, template239, [
       (EN.Certificate.SharedKeys.v35400, maskMove333), (EN.Certificate.SharedKeys.v39715,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 213), mark79, mark213, template239, [
       (EN.Certificate.SharedKeys.v35402, maskMove333), (EN.Certificate.SharedKeys.v39722,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 214), mark79, mark214, template239, [
       (EN.Certificate.SharedKeys.v35403, maskMove333), (EN.Certificate.SharedKeys.v39717,
       maskMove858)]⟩,
     ⟨(blockIndex 79), (blockIndex 215), mark79, mark215, template240, [
       (EN.Certificate.SharedKeys.v35225, maskMove349), (EN.Certificate.SharedKeys.v39618,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 216), mark79, mark216, template240, [
       (EN.Certificate.SharedKeys.v35220, maskMove349), (EN.Certificate.SharedKeys.v39606,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 217), mark79, mark217, template240, [
       (EN.Certificate.SharedKeys.v35227, maskMove349), (EN.Certificate.SharedKeys.v39620,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 218), mark79, mark218, template240, [
       (EN.Certificate.SharedKeys.v35226, maskMove349), (EN.Certificate.SharedKeys.v39621,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 219), mark79, mark219, template240, [
       (EN.Certificate.SharedKeys.v35228, maskMove349), (EN.Certificate.SharedKeys.v39625,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 220), mark79, mark220, template240, [
       (EN.Certificate.SharedKeys.v35231, maskMove349), (EN.Certificate.SharedKeys.v39629,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 221), mark79, mark221, template240, [
       (EN.Certificate.SharedKeys.v35230, maskMove349), (EN.Certificate.SharedKeys.v39627,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 222), mark79, mark222, template240, [
       (EN.Certificate.SharedKeys.v35229, maskMove349), (EN.Certificate.SharedKeys.v39622,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 223), mark79, mark223, template240, [
       (EN.Certificate.SharedKeys.v35232, maskMove349), (EN.Certificate.SharedKeys.v39624,
       maskMove876)]⟩,
     ⟨(blockIndex 79), (blockIndex 224), mark79, mark224, template241, [
       (EN.Certificate.SharedKeys.v35404, maskMove354), (EN.Certificate.SharedKeys.v39723,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 225), mark79, mark225, template241, [
       (EN.Certificate.SharedKeys.v35395, maskMove354), (EN.Certificate.SharedKeys.v39711,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 226), mark79, mark226, template241, [
       (EN.Certificate.SharedKeys.v35407, maskMove354), (EN.Certificate.SharedKeys.v39725,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 227), mark79, mark227, template241, [
       (EN.Certificate.SharedKeys.v35406, maskMove354), (EN.Certificate.SharedKeys.v39726,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 228), mark79, mark228, template241, [
       (EN.Certificate.SharedKeys.v35405, maskMove354), (EN.Certificate.SharedKeys.v39698,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 229), mark79, mark229, template241, [
       (EN.Certificate.SharedKeys.v35408, maskMove354), (EN.Certificate.SharedKeys.v39730,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 230), mark79, mark230, template241, [
       (EN.Certificate.SharedKeys.v35411, maskMove354), (EN.Certificate.SharedKeys.v39734,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 231), mark79, mark231, template241, [
       (EN.Certificate.SharedKeys.v35410, maskMove354), (EN.Certificate.SharedKeys.v39732,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 232), mark79, mark232, template241, [
       (EN.Certificate.SharedKeys.v35409, maskMove354), (EN.Certificate.SharedKeys.v39727,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 233), mark79, mark233, template241, [
       (EN.Certificate.SharedKeys.v35412, maskMove354), (EN.Certificate.SharedKeys.v39729,
       maskMove878)]⟩,
     ⟨(blockIndex 79), (blockIndex 234), mark79, mark234, template242, [
       (EN.Certificate.SharedKeys.v35960, maskMove358), (EN.Certificate.SharedKeys.v40200,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 235), mark79, mark235, template242, [
       (EN.Certificate.SharedKeys.v35961, maskMove358), (EN.Certificate.SharedKeys.v40201,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 236), mark79, mark236, template242, [
       (EN.Certificate.SharedKeys.v35963, maskMove358), (EN.Certificate.SharedKeys.v40203,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 237), mark79, mark237, template242, [
       (EN.Certificate.SharedKeys.v35962, maskMove358), (EN.Certificate.SharedKeys.v40204,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 238), mark79, mark238, template242, [
       (EN.Certificate.SharedKeys.v35964, maskMove358), (EN.Certificate.SharedKeys.v40209,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 239), mark79, mark239, template242, [
       (EN.Certificate.SharedKeys.v35966, maskMove358), (EN.Certificate.SharedKeys.v40211,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 240), mark79, mark240, template242, [
       (EN.Certificate.SharedKeys.v35965, maskMove358), (EN.Certificate.SharedKeys.v40205,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 241), mark79, mark241, template242, [
       (EN.Certificate.SharedKeys.v35968, maskMove358), (EN.Certificate.SharedKeys.v40213,
       maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 242), mark79, mark242, template242, [
       (EN.Certificate.SharedKeys.v35967, maskMove358), (EN.Certificate.SharedKeys.v40206,
       maskMove883)]⟩] (by checked_rfl)

end Representatives6624

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6656


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 243), mark79, mark243, template242, [
      (EN.Certificate.SharedKeys.v35969, maskMove358), (EN.Certificate.SharedKeys.v40208,
      maskMove883)]⟩,
     ⟨(blockIndex 79), (blockIndex 244), mark79, mark244, template243, [
       (EN.Certificate.SharedKeys.v36094, maskMove364), (EN.Certificate.SharedKeys.v40276,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 245), mark79, mark245, template243, [
       (EN.Certificate.SharedKeys.v36095, maskMove364), (EN.Certificate.SharedKeys.v40277,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 246), mark79, mark246, template243, [
       (EN.Certificate.SharedKeys.v36098, maskMove364), (EN.Certificate.SharedKeys.v40279,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 247), mark79, mark247, template243, [
       (EN.Certificate.SharedKeys.v36097, maskMove364), (EN.Certificate.SharedKeys.v40280,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 248), mark79, mark248, template243, [
       (EN.Certificate.SharedKeys.v36096, maskMove364), (EN.Certificate.SharedKeys.v40266,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 249), mark79, mark249, template243, [
       (EN.Certificate.SharedKeys.v36099, maskMove364), (EN.Certificate.SharedKeys.v40285,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 250), mark79, mark250, template243, [
       (EN.Certificate.SharedKeys.v36101, maskMove364), (EN.Certificate.SharedKeys.v40287,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 251), mark79, mark251, template243, [
       (EN.Certificate.SharedKeys.v36100, maskMove364), (EN.Certificate.SharedKeys.v40281,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 252), mark79, mark252, template243, [
       (EN.Certificate.SharedKeys.v36103, maskMove364), (EN.Certificate.SharedKeys.v40289,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 253), mark79, mark253, template243, [
       (EN.Certificate.SharedKeys.v36102, maskMove364), (EN.Certificate.SharedKeys.v40282,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 254), mark79, mark254, template243, [
       (EN.Certificate.SharedKeys.v36104, maskMove364), (EN.Certificate.SharedKeys.v40284,
       maskMove889)]⟩,
     ⟨(blockIndex 79), (blockIndex 255), mark79, mark255, template244, [
       (EN.Certificate.SharedKeys.v38610, maskMove446), (EN.Certificate.SharedKeys.v40466,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 256), mark79, mark256, template244, [
       (EN.Certificate.SharedKeys.v38611, maskMove446), (EN.Certificate.SharedKeys.v40467,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 257), mark79, mark257, template244, [
       (EN.Certificate.SharedKeys.v38612, maskMove446), (EN.Certificate.SharedKeys.v40468,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 258), mark79, mark258, template244, [
       (EN.Certificate.SharedKeys.v38614, maskMove446), (EN.Certificate.SharedKeys.v40469,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 259), mark79, mark259, template244, [
       (EN.Certificate.SharedKeys.v38617, maskMove446), (EN.Certificate.SharedKeys.v40472,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 260), mark79, mark260, template244, [
       (EN.Certificate.SharedKeys.v38618, maskMove446), (EN.Certificate.SharedKeys.v40473,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 261), mark79, mark261, template244, [
       (EN.Certificate.SharedKeys.v38620, maskMove446), (EN.Certificate.SharedKeys.v40474,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 262), mark79, mark262, template244, [
       (EN.Certificate.SharedKeys.v38615, maskMove446), (EN.Certificate.SharedKeys.v40470,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 263), mark79, mark263, template244, [
       (EN.Certificate.SharedKeys.v38616, maskMove446), (EN.Certificate.SharedKeys.v40471,
       maskMove959)]⟩,
     ⟨(blockIndex 79), (blockIndex 264), mark79, mark264, template245, [
       (EN.Certificate.SharedKeys.v38671, maskMove450), (EN.Certificate.SharedKeys.v40512,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 265), mark79, mark265, template245, [
       (EN.Certificate.SharedKeys.v38672, maskMove450), (EN.Certificate.SharedKeys.v40513,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 266), mark79, mark266, template245, [
       (EN.Certificate.SharedKeys.v38673, maskMove450), (EN.Certificate.SharedKeys.v40514,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 267), mark79, mark267, template245, [
       (EN.Certificate.SharedKeys.v38675, maskMove450), (EN.Certificate.SharedKeys.v40515,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 268), mark79, mark268, template245, [
       (EN.Certificate.SharedKeys.v38662, maskMove450), (EN.Certificate.SharedKeys.v40505,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 269), mark79, mark269, template245, [
       (EN.Certificate.SharedKeys.v38678, maskMove450), (EN.Certificate.SharedKeys.v40518,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 270), mark79, mark270, template245, [
       (EN.Certificate.SharedKeys.v38679, maskMove450), (EN.Certificate.SharedKeys.v40519,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 271), mark79, mark271, template245, [
       (EN.Certificate.SharedKeys.v38681, maskMove450), (EN.Certificate.SharedKeys.v40520,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 272), mark79, mark272, template245, [
       (EN.Certificate.SharedKeys.v38676, maskMove450), (EN.Certificate.SharedKeys.v40516,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 273), mark79, mark273, template245, [
       (EN.Certificate.SharedKeys.v38677, maskMove450), (EN.Certificate.SharedKeys.v40517,
       maskMove965)]⟩,
     ⟨(blockIndex 79), (blockIndex 274), mark79, mark274, template246, [
       (EN.Certificate.SharedKeys.v39605, maskMove453), (EN.Certificate.SharedKeys.v40693,
       maskMove970)]⟩] (by checked_rfl)

end Representatives6656

namespace Representatives6688


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 275), mark79, mark275, template246, [
      (EN.Certificate.SharedKeys.v39606, maskMove453), (EN.Certificate.SharedKeys.v40694,
      maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 276), mark79, mark276, template246, [
       (EN.Certificate.SharedKeys.v39607, maskMove453), (EN.Certificate.SharedKeys.v40695,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 277), mark79, mark277, template246, [
       (EN.Certificate.SharedKeys.v39609, maskMove453), (EN.Certificate.SharedKeys.v40696,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 278), mark79, mark278, template246, [
       (EN.Certificate.SharedKeys.v39613, maskMove453), (EN.Certificate.SharedKeys.v40700,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 279), mark79, mark279, template246, [
       (EN.Certificate.SharedKeys.v39614, maskMove453), (EN.Certificate.SharedKeys.v40701,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 280), mark79, mark280, template246, [
       (EN.Certificate.SharedKeys.v39610, maskMove453), (EN.Certificate.SharedKeys.v40697,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 281), mark79, mark281, template246, [
       (EN.Certificate.SharedKeys.v39616, maskMove453), (EN.Certificate.SharedKeys.v40702,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 282), mark79, mark282, template246, [
       (EN.Certificate.SharedKeys.v39611, maskMove453), (EN.Certificate.SharedKeys.v40698,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 283), mark79, mark283, template246, [
       (EN.Certificate.SharedKeys.v39612, maskMove453), (EN.Certificate.SharedKeys.v40699,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 284), mark79, mark284, template247, [
       (EN.Certificate.SharedKeys.v39710, maskMove456), (EN.Certificate.SharedKeys.v40769,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 285), mark79, mark285, template247, [
       (EN.Certificate.SharedKeys.v39711, maskMove456), (EN.Certificate.SharedKeys.v40770,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 286), mark79, mark286, template247, [
       (EN.Certificate.SharedKeys.v39712, maskMove456), (EN.Certificate.SharedKeys.v40771,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 287), mark79, mark287, template247, [
       (EN.Certificate.SharedKeys.v39714, maskMove456), (EN.Certificate.SharedKeys.v40772,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 288), mark79, mark288, template247, [
       (EN.Certificate.SharedKeys.v39697, maskMove456), (EN.Certificate.SharedKeys.v40759,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 289), mark79, mark289, template247, [
       (EN.Certificate.SharedKeys.v39718, maskMove456), (EN.Certificate.SharedKeys.v40776,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 290), mark79, mark290, template247, [
       (EN.Certificate.SharedKeys.v39719, maskMove456), (EN.Certificate.SharedKeys.v40777,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 291), mark79, mark291, template247, [
       (EN.Certificate.SharedKeys.v39715, maskMove456), (EN.Certificate.SharedKeys.v40773,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 292), mark79, mark292, template247, [
       (EN.Certificate.SharedKeys.v39721, maskMove456), (EN.Certificate.SharedKeys.v40778,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 293), mark79, mark293, template247, [
       (EN.Certificate.SharedKeys.v39716, maskMove456), (EN.Certificate.SharedKeys.v40774,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 294), mark79, mark294, template247, [
       (EN.Certificate.SharedKeys.v39717, maskMove456), (EN.Certificate.SharedKeys.v40775,
       maskMove973)]⟩,
     ⟨(blockIndex 79), (blockIndex 295), mark79, mark295, template248, [
       (EN.Certificate.SharedKeys.v39618, maskMove484), (EN.Certificate.SharedKeys.v40703,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 296), mark79, mark296, template248, [
       (EN.Certificate.SharedKeys.v39606, maskMove484), (EN.Certificate.SharedKeys.v40694,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 297), mark79, mark297, template248, [
       (EN.Certificate.SharedKeys.v39619, maskMove484), (EN.Certificate.SharedKeys.v40704,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 298), mark79, mark298, template248, [
       (EN.Certificate.SharedKeys.v39621, maskMove484), (EN.Certificate.SharedKeys.v40705,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 299), mark79, mark299, template248, [
       (EN.Certificate.SharedKeys.v39625, maskMove484), (EN.Certificate.SharedKeys.v40709,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 300), mark79, mark300, template248, [
       (EN.Certificate.SharedKeys.v39628, maskMove484), (EN.Certificate.SharedKeys.v40711,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 301), mark79, mark301, template248, [
       (EN.Certificate.SharedKeys.v39626, maskMove484), (EN.Certificate.SharedKeys.v40710,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 302), mark79, mark302, template248, [
       (EN.Certificate.SharedKeys.v39622, maskMove484), (EN.Certificate.SharedKeys.v40706,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 303), mark79, mark303, template248, [
       (EN.Certificate.SharedKeys.v39623, maskMove484), (EN.Certificate.SharedKeys.v40707,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 304), mark79, mark304, template248, [
       (EN.Certificate.SharedKeys.v39624, maskMove484), (EN.Certificate.SharedKeys.v40708,
       maskMove1014)]⟩,
     ⟨(blockIndex 79), (blockIndex 305), mark79, mark305, template249, [
       (EN.Certificate.SharedKeys.v39723, maskMove487), (EN.Certificate.SharedKeys.v40779,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 306), mark79, mark306, template249, [
       (EN.Certificate.SharedKeys.v39711, maskMove487), (EN.Certificate.SharedKeys.v40770,
       maskMove1017)]⟩] (by checked_rfl)

end Representatives6688

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6720


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 307), mark79, mark307, template249, [
      (EN.Certificate.SharedKeys.v39724, maskMove487), (EN.Certificate.SharedKeys.v40780,
      maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 308), mark79, mark308, template249, [
       (EN.Certificate.SharedKeys.v39726, maskMove487), (EN.Certificate.SharedKeys.v40781,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 309), mark79, mark309, template249, [
       (EN.Certificate.SharedKeys.v39698, maskMove487), (EN.Certificate.SharedKeys.v40760,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 310), mark79, mark310, template249, [
       (EN.Certificate.SharedKeys.v39730, maskMove487), (EN.Certificate.SharedKeys.v40785,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 311), mark79, mark311, template249, [
       (EN.Certificate.SharedKeys.v39733, maskMove487), (EN.Certificate.SharedKeys.v40787,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 312), mark79, mark312, template249, [
       (EN.Certificate.SharedKeys.v39731, maskMove487), (EN.Certificate.SharedKeys.v40786,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 313), mark79, mark313, template249, [
       (EN.Certificate.SharedKeys.v39727, maskMove487), (EN.Certificate.SharedKeys.v40782,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 314), mark79, mark314, template249, [
       (EN.Certificate.SharedKeys.v39728, maskMove487), (EN.Certificate.SharedKeys.v40783,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 315), mark79, mark315, template249, [
       (EN.Certificate.SharedKeys.v39729, maskMove487), (EN.Certificate.SharedKeys.v40784,
       maskMove1017)]⟩,
     ⟨(blockIndex 79), (blockIndex 316), mark79, mark316, template250, [
       (EN.Certificate.SharedKeys.v40200, maskMove492), (EN.Certificate.SharedKeys.v40834,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 317), mark79, mark317, template250, [
       (EN.Certificate.SharedKeys.v40201, maskMove492), (EN.Certificate.SharedKeys.v40835,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 318), mark79, mark318, template250, [
       (EN.Certificate.SharedKeys.v40202, maskMove492), (EN.Certificate.SharedKeys.v40836,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 319), mark79, mark319, template250, [
       (EN.Certificate.SharedKeys.v40204, maskMove492), (EN.Certificate.SharedKeys.v40837,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 320), mark79, mark320, template250, [
       (EN.Certificate.SharedKeys.v40209, maskMove492), (EN.Certificate.SharedKeys.v40842,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 321), mark79, mark321, template250, [
       (EN.Certificate.SharedKeys.v40210, maskMove492), (EN.Certificate.SharedKeys.v40843,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 322), mark79, mark322, template250, [
       (EN.Certificate.SharedKeys.v40205, maskMove492), (EN.Certificate.SharedKeys.v40838,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 323), mark79, mark323, template250, [
       (EN.Certificate.SharedKeys.v40212, maskMove492), (EN.Certificate.SharedKeys.v40844,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 324), mark79, mark324, template250, [
       (EN.Certificate.SharedKeys.v40206, maskMove492), (EN.Certificate.SharedKeys.v40839,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 325), mark79, mark325, template250, [
       (EN.Certificate.SharedKeys.v40207, maskMove492), (EN.Certificate.SharedKeys.v40840,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 326), mark79, mark326, template250, [
       (EN.Certificate.SharedKeys.v40208, maskMove492), (EN.Certificate.SharedKeys.v40841,
       maskMove1021)]⟩,
     ⟨(blockIndex 79), (blockIndex 327), mark79, mark327, template251, [
       (EN.Certificate.SharedKeys.v40276, maskMove500), (EN.Certificate.SharedKeys.v40870,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 328), mark79, mark328, template251, [
       (EN.Certificate.SharedKeys.v40277, maskMove500), (EN.Certificate.SharedKeys.v40871,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 329), mark79, mark329, template251, [
       (EN.Certificate.SharedKeys.v40278, maskMove500), (EN.Certificate.SharedKeys.v40872,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 330), mark79, mark330, template251, [
       (EN.Certificate.SharedKeys.v40280, maskMove500), (EN.Certificate.SharedKeys.v40873,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 331), mark79, mark331, template251, [
       (EN.Certificate.SharedKeys.v40266, maskMove500), (EN.Certificate.SharedKeys.v40865,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 332), mark79, mark332, template251, [
       (EN.Certificate.SharedKeys.v40285, maskMove500), (EN.Certificate.SharedKeys.v40878,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 333), mark79, mark333, template251, [
       (EN.Certificate.SharedKeys.v40286, maskMove500), (EN.Certificate.SharedKeys.v40879,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 334), mark79, mark334, template251, [
       (EN.Certificate.SharedKeys.v40281, maskMove500), (EN.Certificate.SharedKeys.v40874,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 335), mark79, mark335, template251, [
       (EN.Certificate.SharedKeys.v40288, maskMove500), (EN.Certificate.SharedKeys.v40880,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 336), mark79, mark336, template251, [
       (EN.Certificate.SharedKeys.v40282, maskMove500), (EN.Certificate.SharedKeys.v40875,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 337), mark79, mark337, template251, [
       (EN.Certificate.SharedKeys.v40283, maskMove500), (EN.Certificate.SharedKeys.v40876,
       maskMove1031)]⟩,
     ⟨(blockIndex 79), (blockIndex 338), mark79, mark338, template251, [
       (EN.Certificate.SharedKeys.v40284, maskMove500), (EN.Certificate.SharedKeys.v40877,
       maskMove1031)]⟩] (by checked_rfl)

end Representatives6720

namespace Representatives6752


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 81), mark81, mark81, template230, [
      (EN.Certificate.SharedKeys.v21075, maskMove188), (EN.Certificate.SharedKeys.v31266,
      maskMove713)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), mark81, mark82, template230, [
       (EN.Certificate.SharedKeys.v21077, maskMove188), (EN.Certificate.SharedKeys.v31267,
       maskMove713)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), mark81, mark83, template230, [
       (EN.Certificate.SharedKeys.v21076, maskMove189), (EN.Certificate.SharedKeys.v31259,
       maskMove714)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), mark81, mark84, template230, [
       (EN.Certificate.SharedKeys.v21078, maskMove188), (EN.Certificate.SharedKeys.v31268,
       maskMove713)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), mark81, mark85, template230, [
       (EN.Certificate.SharedKeys.v21079, maskMove188), (EN.Certificate.SharedKeys.v31270,
       maskMove713)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), mark81, mark86, template230, [
       (EN.Certificate.SharedKeys.v21080, maskMove189), (EN.Certificate.SharedKeys.v31269,
       maskMove714)]⟩,
     ⟨(blockIndex 81), (blockIndex 123), mark81, mark123, template231, [
       (EN.Certificate.SharedKeys.v27248, maskMove219), (EN.Certificate.SharedKeys.v36991,
       maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 125), mark81, mark125, template231, [
       (EN.Certificate.SharedKeys.v27251, maskMove220), (EN.Certificate.SharedKeys.v36992,
       maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 126), mark81, mark126, template231, [
       (EN.Certificate.SharedKeys.v27250, maskMove220), (EN.Certificate.SharedKeys.v36991,
       maskMove740)]⟩,
     ⟨(blockIndex 81), (blockIndex 127), mark81, mark127, template231, [
       (EN.Certificate.SharedKeys.v27253, maskMove220), (EN.Certificate.SharedKeys.v36995,
       maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 128), mark81, mark128, template231, [
       (EN.Certificate.SharedKeys.v27252, maskMove220), (EN.Certificate.SharedKeys.v36993,
       maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 129), mark81, mark129, template231, [
       (EN.Certificate.SharedKeys.v27255, maskMove220), (EN.Certificate.SharedKeys.v36995,
       maskMove740)]⟩,
     ⟨(blockIndex 81), (blockIndex 130), mark81, mark130, template231, [
       (EN.Certificate.SharedKeys.v27256, maskMove220), (EN.Certificate.SharedKeys.v36996,
       maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 131), mark81, mark131, template231, [
       (EN.Certificate.SharedKeys.v27257, maskMove220), (EN.Certificate.SharedKeys.v36996,
       maskMove740)]⟩,
     ⟨(blockIndex 81), (blockIndex 151), mark81, mark151, template233, [
       (EN.Certificate.SharedKeys.v31097, maskMove265), (EN.Certificate.SharedKeys.v38067,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 153), mark81, mark153, template233, [
       (EN.Certificate.SharedKeys.v31108, maskMove265), (EN.Certificate.SharedKeys.v38075,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), mark81, mark154, template233, [
       (EN.Certificate.SharedKeys.v31110, maskMove265), (EN.Certificate.SharedKeys.v38077,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), mark81, mark155, template233, [
       (EN.Certificate.SharedKeys.v31111, maskMove265), (EN.Certificate.SharedKeys.v38078,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), mark81, mark156, template233, [
       (EN.Certificate.SharedKeys.v31112, maskMove265), (EN.Certificate.SharedKeys.v38080,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 157), mark81, mark157, template233, [
       (EN.Certificate.SharedKeys.v31113, maskMove265), (EN.Certificate.SharedKeys.v38079,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), mark81, mark160, template233, [
       (EN.Certificate.SharedKeys.v31115, maskMove265), (EN.Certificate.SharedKeys.v38082,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), mark81, mark161, template234, [
       (EN.Certificate.SharedKeys.v31248, maskMove271), (EN.Certificate.SharedKeys.v38108,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), mark81, mark163, template234, [
       (EN.Certificate.SharedKeys.v31257, maskMove271), (EN.Certificate.SharedKeys.v38114,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), mark81, mark164, template234, [
       (EN.Certificate.SharedKeys.v31260, maskMove271), (EN.Certificate.SharedKeys.v38116,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 165), mark81, mark165, template234, [
       (EN.Certificate.SharedKeys.v31258, maskMove271), (EN.Certificate.SharedKeys.v38108,
       maskMove793)]⟩,
     ⟨(blockIndex 81), (blockIndex 166), mark81, mark166, template234, [
       (EN.Certificate.SharedKeys.v31261, maskMove271), (EN.Certificate.SharedKeys.v38117,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 167), mark81, mark167, template234, [
       (EN.Certificate.SharedKeys.v31262, maskMove271), (EN.Certificate.SharedKeys.v38118,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 168), mark81, mark168, template234, [
       (EN.Certificate.SharedKeys.v31263, maskMove271), (EN.Certificate.SharedKeys.v38117,
       maskMove789)]⟩,
     ⟨(blockIndex 81), (blockIndex 171), mark81, mark171, template234, [
       (EN.Certificate.SharedKeys.v31265, maskMove271), (EN.Certificate.SharedKeys.v38118,
       maskMove793)]⟩,
     ⟨(blockIndex 81), (blockIndex 172), mark81, mark172, template235, [
       (EN.Certificate.SharedKeys.v09370, maskMove31)]⟩,
     ⟨(blockIndex 81), (blockIndex 173), mark81, mark173, template236, [
       (EN.Certificate.SharedKeys.v34753, maskMove314), (EN.Certificate.SharedKeys.v38613,
       maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 176), mark81, mark176, template235, [
       (EN.Certificate.SharedKeys.v09403, maskMove31)]⟩] (by checked_rfl)

end Representatives6752

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6784


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 177), mark81, mark177, template236, [
      (EN.Certificate.SharedKeys.v34763, maskMove314), (EN.Certificate.SharedKeys.v38630,
      maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 178), mark81, mark178, template235, [
       (EN.Certificate.SharedKeys.v09414, maskMove31)]⟩,
     ⟨(blockIndex 81), (blockIndex 179), mark81, mark179, template236, [
       (EN.Certificate.SharedKeys.v34759, maskMove314), (EN.Certificate.SharedKeys.v38631,
       maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 180), mark81, mark180, template235, [
       (EN.Certificate.SharedKeys.v09420, maskMove31)]⟩,
     ⟨(blockIndex 81), (blockIndex 181), mark81, mark181, template236, [
       (EN.Certificate.SharedKeys.v34765, maskMove314), (EN.Certificate.SharedKeys.v38634,
       maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 182), mark81, mark182, template235, [
       (EN.Certificate.SharedKeys.v09426, maskMove31)]⟩,
     ⟨(blockIndex 81), (blockIndex 183), mark81, mark183, template236, [
       (EN.Certificate.SharedKeys.v34766, maskMove314), (EN.Certificate.SharedKeys.v38636,
       maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 186), mark81, mark186, template236, [
       (EN.Certificate.SharedKeys.v34768, maskMove314), (EN.Certificate.SharedKeys.v38633,
       maskMove849)]⟩,
     ⟨(blockIndex 81), (blockIndex 187), mark81, mark187, template237, [
       (EN.Certificate.SharedKeys.v34837, maskMove321), (EN.Certificate.SharedKeys.v38674,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 189), mark81, mark189, template237, [
       (EN.Certificate.SharedKeys.v34848, maskMove321), (EN.Certificate.SharedKeys.v38691,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 190), mark81, mark190, template237, [
       (EN.Certificate.SharedKeys.v34844, maskMove321), (EN.Certificate.SharedKeys.v38692,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 191), mark81, mark191, template237, [
       (EN.Certificate.SharedKeys.v34844, maskMove322), (EN.Certificate.SharedKeys.v38664,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 192), mark81, mark192, template237, [
       (EN.Certificate.SharedKeys.v34850, maskMove321), (EN.Certificate.SharedKeys.v38695,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 193), mark81, mark193, template237, [
       (EN.Certificate.SharedKeys.v34851, maskMove321), (EN.Certificate.SharedKeys.v38697,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 195), mark81, mark195, template237, [
       (EN.Certificate.SharedKeys.v34853, maskMove321), (EN.Certificate.SharedKeys.v38694,
       maskMove853)]⟩,
     ⟨(blockIndex 81), (blockIndex 196), mark81, mark196, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove328), (EN.Certificate.SharedKeys.v39608,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 197), mark81, mark197, template238, [
       (EN.Certificate.SharedKeys.v35227, maskMove328), (EN.Certificate.SharedKeys.v39620,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 198), mark81, mark198, template238, [
       (EN.Certificate.SharedKeys.v35239, maskMove328), (EN.Certificate.SharedKeys.v39641,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 199), mark81, mark199, template238, [
       (EN.Certificate.SharedKeys.v35234, maskMove328), (EN.Certificate.SharedKeys.v39642,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 200), mark81, mark200, template238, [
       (EN.Certificate.SharedKeys.v35230, maskMove330), (EN.Certificate.SharedKeys.v39646,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 201), mark81, mark201, template238, [
       (EN.Certificate.SharedKeys.v35241, maskMove328), (EN.Certificate.SharedKeys.v39648,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 202), mark81, mark202, template238, [
       (EN.Certificate.SharedKeys.v35236, maskMove330), (EN.Certificate.SharedKeys.v39643,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 203), mark81, mark203, template238, [
       (EN.Certificate.SharedKeys.v35243, maskMove328), (EN.Certificate.SharedKeys.v39650,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 204), mark81, mark204, template238, [
       (EN.Certificate.SharedKeys.v35245, maskMove328), (EN.Certificate.SharedKeys.v39645,
       maskMove856)]⟩,
     ⟨(blockIndex 81), (blockIndex 205), mark81, mark205, template239, [
       (EN.Certificate.SharedKeys.v35398, maskMove333), (EN.Certificate.SharedKeys.v39713,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 206), mark81, mark206, template239, [
       (EN.Certificate.SharedKeys.v35407, maskMove333), (EN.Certificate.SharedKeys.v39725,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), mark81, mark207, template239, [
       (EN.Certificate.SharedKeys.v35428, maskMove333), (EN.Certificate.SharedKeys.v39746,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 208), mark81, mark208, template239, [
       (EN.Certificate.SharedKeys.v35422, maskMove333), (EN.Certificate.SharedKeys.v39747,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), mark81, mark209, template239, [
       (EN.Certificate.SharedKeys.v35415, maskMove333), (EN.Certificate.SharedKeys.v39700,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 210), mark81, mark210, template239, [
       (EN.Certificate.SharedKeys.v35430, maskMove333), (EN.Certificate.SharedKeys.v39751,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 211), mark81, mark211, template239, [
       (EN.Certificate.SharedKeys.v35432, maskMove333), (EN.Certificate.SharedKeys.v39753,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 212), mark81, mark212, template239, [
       (EN.Certificate.SharedKeys.v35431, maskMove333), (EN.Certificate.SharedKeys.v39748,
       maskMove858)]⟩] (by checked_rfl)

end Representatives6784

namespace Representatives6816


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 213), mark81, mark213, template239, [
      (EN.Certificate.SharedKeys.v35434, maskMove333), (EN.Certificate.SharedKeys.v39755,
      maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), mark81, mark214, template239, [
       (EN.Certificate.SharedKeys.v35436, maskMove333), (EN.Certificate.SharedKeys.v39750,
       maskMove858)]⟩,
     ⟨(blockIndex 81), (blockIndex 234), mark81, mark234, template242, [
       (EN.Certificate.SharedKeys.v35963, maskMove358), (EN.Certificate.SharedKeys.v40203,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 236), mark81, mark236, template242, [
       (EN.Certificate.SharedKeys.v35976, maskMove358), (EN.Certificate.SharedKeys.v40223,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 237), mark81, mark237, template242, [
       (EN.Certificate.SharedKeys.v35971, maskMove358), (EN.Certificate.SharedKeys.v40224,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 238), mark81, mark238, template242, [
       (EN.Certificate.SharedKeys.v35978, maskMove358), (EN.Certificate.SharedKeys.v40228,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 239), mark81, mark239, template242, [
       (EN.Certificate.SharedKeys.v35980, maskMove358), (EN.Certificate.SharedKeys.v40230,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 240), mark81, mark240, template242, [
       (EN.Certificate.SharedKeys.v35979, maskMove358), (EN.Certificate.SharedKeys.v40225,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 243), mark81, mark243, template242, [
       (EN.Certificate.SharedKeys.v35982, maskMove358), (EN.Certificate.SharedKeys.v40227,
       maskMove883)]⟩,
     ⟨(blockIndex 81), (blockIndex 244), mark81, mark244, template243, [
       (EN.Certificate.SharedKeys.v36098, maskMove364), (EN.Certificate.SharedKeys.v40279,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 246), mark81, mark246, template243, [
       (EN.Certificate.SharedKeys.v36118, maskMove364), (EN.Certificate.SharedKeys.v40299,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 247), mark81, mark247, template243, [
       (EN.Certificate.SharedKeys.v36113, maskMove364), (EN.Certificate.SharedKeys.v40300,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 248), mark81, mark248, template243, [
       (EN.Certificate.SharedKeys.v36107, maskMove364), (EN.Certificate.SharedKeys.v40268,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 249), mark81, mark249, template243, [
       (EN.Certificate.SharedKeys.v36120, maskMove364), (EN.Certificate.SharedKeys.v40304,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 250), mark81, mark250, template243, [
       (EN.Certificate.SharedKeys.v36122, maskMove364), (EN.Certificate.SharedKeys.v40306,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 251), mark81, mark251, template243, [
       (EN.Certificate.SharedKeys.v36121, maskMove364), (EN.Certificate.SharedKeys.v40301,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 254), mark81, mark254, template243, [
       (EN.Certificate.SharedKeys.v36124, maskMove364), (EN.Certificate.SharedKeys.v40303,
       maskMove889)]⟩,
     ⟨(blockIndex 81), (blockIndex 255), mark81, mark255, template244, [
       (EN.Certificate.SharedKeys.v38612, maskMove446), (EN.Certificate.SharedKeys.v40468,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 257), mark81, mark257, template244, [
       (EN.Certificate.SharedKeys.v38622, maskMove446), (EN.Certificate.SharedKeys.v40475,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 258), mark81, mark258, template244, [
       (EN.Certificate.SharedKeys.v38624, maskMove446), (EN.Certificate.SharedKeys.v40477,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 259), mark81, mark259, template244, [
       (EN.Certificate.SharedKeys.v38627, maskMove446), (EN.Certificate.SharedKeys.v40481,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 260), mark81, mark260, template244, [
       (EN.Certificate.SharedKeys.v38628, maskMove446), (EN.Certificate.SharedKeys.v40482,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 262), mark81, mark262, template244, [
       (EN.Certificate.SharedKeys.v38625, maskMove446), (EN.Certificate.SharedKeys.v40478,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 263), mark81, mark263, template244, [
       (EN.Certificate.SharedKeys.v38626, maskMove446), (EN.Certificate.SharedKeys.v40480,
       maskMove959)]⟩,
     ⟨(blockIndex 81), (blockIndex 264), mark81, mark264, template245, [
       (EN.Certificate.SharedKeys.v38673, maskMove450), (EN.Certificate.SharedKeys.v40514,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 266), mark81, mark266, template245, [
       (EN.Certificate.SharedKeys.v38683, maskMove450), (EN.Certificate.SharedKeys.v40521,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 267), mark81, mark267, template245, [
       (EN.Certificate.SharedKeys.v38685, maskMove450), (EN.Certificate.SharedKeys.v40523,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 268), mark81, mark268, template245, [
       (EN.Certificate.SharedKeys.v38663, maskMove450), (EN.Certificate.SharedKeys.v40506,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 269), mark81, mark269, template245, [
       (EN.Certificate.SharedKeys.v38688, maskMove450), (EN.Certificate.SharedKeys.v40527,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 270), mark81, mark270, template245, [
       (EN.Certificate.SharedKeys.v38689, maskMove450), (EN.Certificate.SharedKeys.v40528,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 272), mark81, mark272, template245, [
       (EN.Certificate.SharedKeys.v38686, maskMove450), (EN.Certificate.SharedKeys.v40524,
       maskMove965)]⟩,
     ⟨(blockIndex 81), (blockIndex 273), mark81, mark273, template245, [
       (EN.Certificate.SharedKeys.v38687, maskMove450), (EN.Certificate.SharedKeys.v40526,
       maskMove965)]⟩] (by checked_rfl)

end Representatives6816

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6848


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 274), mark81, mark274, template246, [
      (EN.Certificate.SharedKeys.v39607, maskMove453), (EN.Certificate.SharedKeys.v40695,
      maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 275), mark81, mark275, template246, [
       (EN.Certificate.SharedKeys.v39619, maskMove453), (EN.Certificate.SharedKeys.v40704,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 276), mark81, mark276, template246, [
       (EN.Certificate.SharedKeys.v39630, maskMove453), (EN.Certificate.SharedKeys.v40712,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 277), mark81, mark277, template246, [
       (EN.Certificate.SharedKeys.v39632, maskMove453), (EN.Certificate.SharedKeys.v40714,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 278), mark81, mark278, template246, [
       (EN.Certificate.SharedKeys.v39636, maskMove453), (EN.Certificate.SharedKeys.v40719,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 279), mark81, mark279, template246, [
       (EN.Certificate.SharedKeys.v39637, maskMove453), (EN.Certificate.SharedKeys.v40720,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 280), mark81, mark280, template246, [
       (EN.Certificate.SharedKeys.v39633, maskMove453), (EN.Certificate.SharedKeys.v40715,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 281), mark81, mark281, template246, [
       (EN.Certificate.SharedKeys.v39639, maskMove453), (EN.Certificate.SharedKeys.v40722,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 282), mark81, mark282, template246, [
       (EN.Certificate.SharedKeys.v39634, maskMove453), (EN.Certificate.SharedKeys.v40716,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 283), mark81, mark283, template246, [
       (EN.Certificate.SharedKeys.v39635, maskMove453), (EN.Certificate.SharedKeys.v40718,
       maskMove970)]⟩,
     ⟨(blockIndex 81), (blockIndex 284), mark81, mark284, template247, [
       (EN.Certificate.SharedKeys.v39712, maskMove456), (EN.Certificate.SharedKeys.v40771,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 285), mark81, mark285, template247, [
       (EN.Certificate.SharedKeys.v39724, maskMove456), (EN.Certificate.SharedKeys.v40780,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 286), mark81, mark286, template247, [
       (EN.Certificate.SharedKeys.v39735, maskMove456), (EN.Certificate.SharedKeys.v40788,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 287), mark81, mark287, template247, [
       (EN.Certificate.SharedKeys.v39737, maskMove456), (EN.Certificate.SharedKeys.v40790,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 288), mark81, mark288, template247, [
       (EN.Certificate.SharedKeys.v39699, maskMove456), (EN.Certificate.SharedKeys.v40761,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 289), mark81, mark289, template247, [
       (EN.Certificate.SharedKeys.v39741, maskMove456), (EN.Certificate.SharedKeys.v40795,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 290), mark81, mark290, template247, [
       (EN.Certificate.SharedKeys.v39742, maskMove456), (EN.Certificate.SharedKeys.v40796,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 291), mark81, mark291, template247, [
       (EN.Certificate.SharedKeys.v39738, maskMove456), (EN.Certificate.SharedKeys.v40791,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 292), mark81, mark292, template247, [
       (EN.Certificate.SharedKeys.v39744, maskMove456), (EN.Certificate.SharedKeys.v40798,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 293), mark81, mark293, template247, [
       (EN.Certificate.SharedKeys.v39739, maskMove456), (EN.Certificate.SharedKeys.v40792,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 294), mark81, mark294, template247, [
       (EN.Certificate.SharedKeys.v39740, maskMove456), (EN.Certificate.SharedKeys.v40794,
       maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 316), mark81, mark316, template250, [
       (EN.Certificate.SharedKeys.v40202, maskMove492), (EN.Certificate.SharedKeys.v40836,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 318), mark81, mark318, template250, [
       (EN.Certificate.SharedKeys.v40214, maskMove492), (EN.Certificate.SharedKeys.v40845,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 319), mark81, mark319, template250, [
       (EN.Certificate.SharedKeys.v40216, maskMove492), (EN.Certificate.SharedKeys.v40847,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 320), mark81, mark320, template250, [
       (EN.Certificate.SharedKeys.v40220, maskMove492), (EN.Certificate.SharedKeys.v40851,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 321), mark81, mark321, template250, [
       (EN.Certificate.SharedKeys.v40221, maskMove492), (EN.Certificate.SharedKeys.v40852,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 322), mark81, mark322, template250, [
       (EN.Certificate.SharedKeys.v40217, maskMove492), (EN.Certificate.SharedKeys.v40840,
       maskMove1025)]⟩,
     ⟨(blockIndex 81), (blockIndex 325), mark81, mark325, template250, [
       (EN.Certificate.SharedKeys.v40218, maskMove492), (EN.Certificate.SharedKeys.v40848,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 326), mark81, mark326, template250, [
       (EN.Certificate.SharedKeys.v40219, maskMove492), (EN.Certificate.SharedKeys.v40850,
       maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 327), mark81, mark327, template251, [
       (EN.Certificate.SharedKeys.v40278, maskMove500), (EN.Certificate.SharedKeys.v40872,
       maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 329), mark81, mark329, template251, [
       (EN.Certificate.SharedKeys.v40290, maskMove500), (EN.Certificate.SharedKeys.v40881,
       maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 330), mark81, mark330, template251, [
       (EN.Certificate.SharedKeys.v40292, maskMove500), (EN.Certificate.SharedKeys.v40883,
       maskMove1031)]⟩] (by checked_rfl)

end Representatives6848

namespace Representatives6880


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 331), mark81, mark331, template251, [
      (EN.Certificate.SharedKeys.v40267, maskMove500), (EN.Certificate.SharedKeys.v40866,
      maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 332), mark81, mark332, template251, [
       (EN.Certificate.SharedKeys.v40296, maskMove500), (EN.Certificate.SharedKeys.v40887,
       maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 333), mark81, mark333, template251, [
       (EN.Certificate.SharedKeys.v40297, maskMove500), (EN.Certificate.SharedKeys.v40888,
       maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 334), mark81, mark334, template251, [
       (EN.Certificate.SharedKeys.v40293, maskMove500), (EN.Certificate.SharedKeys.v40876,
       maskMove1035)]⟩,
     ⟨(blockIndex 81), (blockIndex 337), mark81, mark337, template251, [
       (EN.Certificate.SharedKeys.v40294, maskMove500), (EN.Certificate.SharedKeys.v40884,
       maskMove1031)]⟩,
     ⟨(blockIndex 81), (blockIndex 338), mark81, mark338, template251, [
       (EN.Certificate.SharedKeys.v40295, maskMove500), (EN.Certificate.SharedKeys.v40886,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), mark82, mark82, template230, [
       (EN.Certificate.SharedKeys.v21081, maskMove188), (EN.Certificate.SharedKeys.v31272,
       maskMove713)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), mark82, mark83, template230, [
       (EN.Certificate.SharedKeys.v21077, maskMove191), (EN.Certificate.SharedKeys.v31260,
       maskMove714)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), mark82, mark84, template230, [
       (EN.Certificate.SharedKeys.v21082, maskMove188), (EN.Certificate.SharedKeys.v31273,
       maskMove713)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), mark82, mark85, template230, [
       (EN.Certificate.SharedKeys.v21083, maskMove188), (EN.Certificate.SharedKeys.v31275,
       maskMove713)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), mark82, mark86, template230, [
       (EN.Certificate.SharedKeys.v21083, maskMove191), (EN.Certificate.SharedKeys.v31274,
       maskMove714)]⟩,
     ⟨(blockIndex 82), (blockIndex 125), mark82, mark125, template231, [
       (EN.Certificate.SharedKeys.v27269, maskMove219), (EN.Certificate.SharedKeys.v36998,
       maskMove738)]⟩,
     ⟨(blockIndex 82), (blockIndex 126), mark82, mark126, template231, [
       (EN.Certificate.SharedKeys.v27261, maskMove219), (EN.Certificate.SharedKeys.v36992,
       maskMove737)]⟩,
     ⟨(blockIndex 82), (blockIndex 127), mark82, mark127, template231, [
       (EN.Certificate.SharedKeys.v27270, maskMove219), (EN.Certificate.SharedKeys.v36999,
       maskMove736)]⟩,
     ⟨(blockIndex 82), (blockIndex 128), mark82, mark128, template231, [
       (EN.Certificate.SharedKeys.v27270, maskMove220), (EN.Certificate.SharedKeys.v36999,
       maskMove738)]⟩,
     ⟨(blockIndex 82), (blockIndex 129), mark82, mark129, template231, [
       (EN.Certificate.SharedKeys.v27271, maskMove219), (EN.Certificate.SharedKeys.v36999,
       maskMove737)]⟩,
     ⟨(blockIndex 82), (blockIndex 130), mark82, mark130, template231, [
       (EN.Certificate.SharedKeys.v27272, maskMove219), (EN.Certificate.SharedKeys.v37000,
       maskMove738)]⟩,
     ⟨(blockIndex 82), (blockIndex 131), mark82, mark131, template231, [
       (EN.Certificate.SharedKeys.v27273, maskMove220), (EN.Certificate.SharedKeys.v37000,
       maskMove740)]⟩,
     ⟨(blockIndex 82), (blockIndex 151), mark82, mark151, template233, [
       (EN.Certificate.SharedKeys.v31099, maskMove265), (EN.Certificate.SharedKeys.v38068,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 153), mark82, mark153, template233, [
       (EN.Certificate.SharedKeys.v31110, maskMove265), (EN.Certificate.SharedKeys.v38077,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 154), mark82, mark154, template233, [
       (EN.Certificate.SharedKeys.v31123, maskMove265), (EN.Certificate.SharedKeys.v38084,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 155), mark82, mark155, template233, [
       (EN.Certificate.SharedKeys.v31124, maskMove265), (EN.Certificate.SharedKeys.v38085,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 156), mark82, mark156, template233, [
       (EN.Certificate.SharedKeys.v31125, maskMove265), (EN.Certificate.SharedKeys.v38087,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 157), mark82, mark157, template233, [
       (EN.Certificate.SharedKeys.v31126, maskMove265), (EN.Certificate.SharedKeys.v38086,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 160), mark82, mark160, template233, [
       (EN.Certificate.SharedKeys.v31128, maskMove265), (EN.Certificate.SharedKeys.v38088,
       maskMove778)]⟩,
     ⟨(blockIndex 82), (blockIndex 161), mark82, mark161, template234, [
       (EN.Certificate.SharedKeys.v31250, maskMove271), (EN.Certificate.SharedKeys.v38109,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 163), mark82, mark163, template234, [
       (EN.Certificate.SharedKeys.v31260, maskMove271), (EN.Certificate.SharedKeys.v38116,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 164), mark82, mark164, template234, [
       (EN.Certificate.SharedKeys.v31272, maskMove271), (EN.Certificate.SharedKeys.v38120,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 165), mark82, mark165, template234, [
       (EN.Certificate.SharedKeys.v31260, maskMove272), (EN.Certificate.SharedKeys.v38109,
       maskMove793)]⟩,
     ⟨(blockIndex 82), (blockIndex 166), mark82, mark166, template234, [
       (EN.Certificate.SharedKeys.v31273, maskMove271), (EN.Certificate.SharedKeys.v38121,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 167), mark82, mark167, template234, [
       (EN.Certificate.SharedKeys.v31274, maskMove271), (EN.Certificate.SharedKeys.v38122,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 168), mark82, mark168, template234, [
       (EN.Certificate.SharedKeys.v31274, maskMove272), (EN.Certificate.SharedKeys.v38121,
       maskMove789)]⟩] (by checked_rfl)

end Representatives6880

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6912


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 171), mark82, mark171, template234, [
      (EN.Certificate.SharedKeys.v31276, maskMove271), (EN.Certificate.SharedKeys.v38122,
      maskMove793)]⟩,
     ⟨(blockIndex 82), (blockIndex 172), mark82, mark172, template235, [
       (EN.Certificate.SharedKeys.v09377, maskMove31)]⟩,
     ⟨(blockIndex 82), (blockIndex 173), mark82, mark173, template236, [
       (EN.Certificate.SharedKeys.v34752, maskMove314), (EN.Certificate.SharedKeys.v38614,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 176), mark82, mark176, template235, [
       (EN.Certificate.SharedKeys.v09414, maskMove31)]⟩,
     ⟨(blockIndex 82), (blockIndex 177), mark82, mark177, template236, [
       (EN.Certificate.SharedKeys.v34759, maskMove314), (EN.Certificate.SharedKeys.v38631,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 178), mark82, mark178, template235, [
       (EN.Certificate.SharedKeys.v09440, maskMove31)]⟩,
     ⟨(blockIndex 82), (blockIndex 179), mark82, mark179, template236, [
       (EN.Certificate.SharedKeys.v34758, maskMove314), (EN.Certificate.SharedKeys.v38637,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 180), mark82, mark180, template235, [
       (EN.Certificate.SharedKeys.v09445, maskMove31)]⟩,
     ⟨(blockIndex 82), (blockIndex 181), mark82, mark181, template236, [
       (EN.Certificate.SharedKeys.v34760, maskMove314), (EN.Certificate.SharedKeys.v38640,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 182), mark82, mark182, template235, [
       (EN.Certificate.SharedKeys.v09450, maskMove31)]⟩,
     ⟨(blockIndex 82), (blockIndex 183), mark82, mark183, template236, [
       (EN.Certificate.SharedKeys.v34761, maskMove314), (EN.Certificate.SharedKeys.v38642,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 186), mark82, mark186, template236, [
       (EN.Certificate.SharedKeys.v34762, maskMove314), (EN.Certificate.SharedKeys.v38639,
       maskMove849)]⟩,
     ⟨(blockIndex 82), (blockIndex 187), mark82, mark187, template237, [
       (EN.Certificate.SharedKeys.v34836, maskMove321), (EN.Certificate.SharedKeys.v38675,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 189), mark82, mark189, template237, [
       (EN.Certificate.SharedKeys.v34844, maskMove321), (EN.Certificate.SharedKeys.v38692,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 190), mark82, mark190, template237, [
       (EN.Certificate.SharedKeys.v34842, maskMove321), (EN.Certificate.SharedKeys.v38698,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 191), mark82, mark191, template237, [
       (EN.Certificate.SharedKeys.v34843, maskMove321), (EN.Certificate.SharedKeys.v38665,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 192), mark82, mark192, template237, [
       (EN.Certificate.SharedKeys.v34845, maskMove321), (EN.Certificate.SharedKeys.v38701,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 193), mark82, mark193, template237, [
       (EN.Certificate.SharedKeys.v34846, maskMove321), (EN.Certificate.SharedKeys.v38703,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 195), mark82, mark195, template237, [
       (EN.Certificate.SharedKeys.v34847, maskMove321), (EN.Certificate.SharedKeys.v38700,
       maskMove853)]⟩,
     ⟨(blockIndex 82), (blockIndex 196), mark82, mark196, template238, [
       (EN.Certificate.SharedKeys.v35221, maskMove328), (EN.Certificate.SharedKeys.v39609,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 197), mark82, mark197, template238, [
       (EN.Certificate.SharedKeys.v35226, maskMove328), (EN.Certificate.SharedKeys.v39621,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 198), mark82, mark198, template238, [
       (EN.Certificate.SharedKeys.v35234, maskMove328), (EN.Certificate.SharedKeys.v39642,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 199), mark82, mark199, template238, [
       (EN.Certificate.SharedKeys.v35233, maskMove328), (EN.Certificate.SharedKeys.v39651,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 200), mark82, mark200, template238, [
       (EN.Certificate.SharedKeys.v35229, maskMove330), (EN.Certificate.SharedKeys.v39655,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 201), mark82, mark201, template238, [
       (EN.Certificate.SharedKeys.v35236, maskMove328), (EN.Certificate.SharedKeys.v39657,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 202), mark82, mark202, template238, [
       (EN.Certificate.SharedKeys.v35235, maskMove328), (EN.Certificate.SharedKeys.v39652,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 203), mark82, mark203, template238, [
       (EN.Certificate.SharedKeys.v35237, maskMove328), (EN.Certificate.SharedKeys.v39659,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 204), mark82, mark204, template238, [
       (EN.Certificate.SharedKeys.v35238, maskMove328), (EN.Certificate.SharedKeys.v39654,
       maskMove856)]⟩,
     ⟨(blockIndex 82), (blockIndex 205), mark82, mark205, template239, [
       (EN.Certificate.SharedKeys.v35397, maskMove333), (EN.Certificate.SharedKeys.v39714,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 206), mark82, mark206, template239, [
       (EN.Certificate.SharedKeys.v35406, maskMove333), (EN.Certificate.SharedKeys.v39726,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 207), mark82, mark207, template239, [
       (EN.Certificate.SharedKeys.v35422, maskMove333), (EN.Certificate.SharedKeys.v39747,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 208), mark82, mark208, template239, [
       (EN.Certificate.SharedKeys.v35421, maskMove333), (EN.Certificate.SharedKeys.v39756,
       maskMove858)]⟩] (by checked_rfl)

end Representatives6912

namespace Representatives6944


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 209), mark82, mark209, template239, [
      (EN.Certificate.SharedKeys.v35414, maskMove333), (EN.Certificate.SharedKeys.v39701,
      maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 210), mark82, mark210, template239, [
       (EN.Certificate.SharedKeys.v35423, maskMove333), (EN.Certificate.SharedKeys.v39760,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 211), mark82, mark211, template239, [
       (EN.Certificate.SharedKeys.v35425, maskMove333), (EN.Certificate.SharedKeys.v39762,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 212), mark82, mark212, template239, [
       (EN.Certificate.SharedKeys.v35424, maskMove333), (EN.Certificate.SharedKeys.v39757,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 213), mark82, mark213, template239, [
       (EN.Certificate.SharedKeys.v35426, maskMove333), (EN.Certificate.SharedKeys.v39764,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 214), mark82, mark214, template239, [
       (EN.Certificate.SharedKeys.v35427, maskMove333), (EN.Certificate.SharedKeys.v39759,
       maskMove858)]⟩,
     ⟨(blockIndex 82), (blockIndex 234), mark82, mark234, template242, [
       (EN.Certificate.SharedKeys.v35962, maskMove358), (EN.Certificate.SharedKeys.v40204,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 236), mark82, mark236, template242, [
       (EN.Certificate.SharedKeys.v35971, maskMove358), (EN.Certificate.SharedKeys.v40224,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 237), mark82, mark237, template242, [
       (EN.Certificate.SharedKeys.v35970, maskMove358), (EN.Certificate.SharedKeys.v40231,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 238), mark82, mark238, template242, [
       (EN.Certificate.SharedKeys.v35972, maskMove358), (EN.Certificate.SharedKeys.v40235,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 239), mark82, mark239, template242, [
       (EN.Certificate.SharedKeys.v35974, maskMove358), (EN.Certificate.SharedKeys.v40237,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 240), mark82, mark240, template242, [
       (EN.Certificate.SharedKeys.v35973, maskMove358), (EN.Certificate.SharedKeys.v40232,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 243), mark82, mark243, template242, [
       (EN.Certificate.SharedKeys.v35975, maskMove358), (EN.Certificate.SharedKeys.v40234,
       maskMove883)]⟩,
     ⟨(blockIndex 82), (blockIndex 244), mark82, mark244, template243, [
       (EN.Certificate.SharedKeys.v36097, maskMove364), (EN.Certificate.SharedKeys.v40280,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 246), mark82, mark246, template243, [
       (EN.Certificate.SharedKeys.v36113, maskMove364), (EN.Certificate.SharedKeys.v40300,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 247), mark82, mark247, template243, [
       (EN.Certificate.SharedKeys.v36112, maskMove364), (EN.Certificate.SharedKeys.v40307,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 248), mark82, mark248, template243, [
       (EN.Certificate.SharedKeys.v36106, maskMove364), (EN.Certificate.SharedKeys.v40269,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 249), mark82, mark249, template243, [
       (EN.Certificate.SharedKeys.v36114, maskMove364), (EN.Certificate.SharedKeys.v40311,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 250), mark82, mark250, template243, [
       (EN.Certificate.SharedKeys.v36116, maskMove364), (EN.Certificate.SharedKeys.v40313,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 251), mark82, mark251, template243, [
       (EN.Certificate.SharedKeys.v36115, maskMove364), (EN.Certificate.SharedKeys.v40308,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 254), mark82, mark254, template243, [
       (EN.Certificate.SharedKeys.v36117, maskMove364), (EN.Certificate.SharedKeys.v40310,
       maskMove889)]⟩,
     ⟨(blockIndex 82), (blockIndex 255), mark82, mark255, template244, [
       (EN.Certificate.SharedKeys.v38614, maskMove446), (EN.Certificate.SharedKeys.v40469,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 257), mark82, mark257, template244, [
       (EN.Certificate.SharedKeys.v38624, maskMove446), (EN.Certificate.SharedKeys.v40477,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 258), mark82, mark258, template244, [
       (EN.Certificate.SharedKeys.v38637, maskMove446), (EN.Certificate.SharedKeys.v40484,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 259), mark82, mark259, template244, [
       (EN.Certificate.SharedKeys.v38640, maskMove446), (EN.Certificate.SharedKeys.v40487,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 260), mark82, mark260, template244, [
       (EN.Certificate.SharedKeys.v38641, maskMove446), (EN.Certificate.SharedKeys.v40488,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 262), mark82, mark262, template244, [
       (EN.Certificate.SharedKeys.v38638, maskMove446), (EN.Certificate.SharedKeys.v40485,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 263), mark82, mark263, template244, [
       (EN.Certificate.SharedKeys.v38639, maskMove446), (EN.Certificate.SharedKeys.v40486,
       maskMove959)]⟩,
     ⟨(blockIndex 82), (blockIndex 264), mark82, mark264, template245, [
       (EN.Certificate.SharedKeys.v38675, maskMove450), (EN.Certificate.SharedKeys.v40515,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 266), mark82, mark266, template245, [
       (EN.Certificate.SharedKeys.v38685, maskMove450), (EN.Certificate.SharedKeys.v40523,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 267), mark82, mark267, template245, [
       (EN.Certificate.SharedKeys.v38698, maskMove450), (EN.Certificate.SharedKeys.v40530,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 268), mark82, mark268, template245, [
       (EN.Certificate.SharedKeys.v38665, maskMove450), (EN.Certificate.SharedKeys.v40507,
       maskMove965)]⟩] (by checked_rfl)

end Representatives6944

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives6976


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 269), mark82, mark269, template245, [
      (EN.Certificate.SharedKeys.v38701, maskMove450), (EN.Certificate.SharedKeys.v40533,
      maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 270), mark82, mark270, template245, [
       (EN.Certificate.SharedKeys.v38702, maskMove450), (EN.Certificate.SharedKeys.v40534,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 272), mark82, mark272, template245, [
       (EN.Certificate.SharedKeys.v38699, maskMove450), (EN.Certificate.SharedKeys.v40531,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 273), mark82, mark273, template245, [
       (EN.Certificate.SharedKeys.v38700, maskMove450), (EN.Certificate.SharedKeys.v40532,
       maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 274), mark82, mark274, template246, [
       (EN.Certificate.SharedKeys.v39609, maskMove453), (EN.Certificate.SharedKeys.v40696,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 275), mark82, mark275, template246, [
       (EN.Certificate.SharedKeys.v39621, maskMove453), (EN.Certificate.SharedKeys.v40705,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 276), mark82, mark276, template246, [
       (EN.Certificate.SharedKeys.v39632, maskMove453), (EN.Certificate.SharedKeys.v40714,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 277), mark82, mark277, template246, [
       (EN.Certificate.SharedKeys.v39651, maskMove453), (EN.Certificate.SharedKeys.v40724,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 278), mark82, mark278, template246, [
       (EN.Certificate.SharedKeys.v39655, maskMove453), (EN.Certificate.SharedKeys.v40728,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 279), mark82, mark279, template246, [
       (EN.Certificate.SharedKeys.v39656, maskMove453), (EN.Certificate.SharedKeys.v40729,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 280), mark82, mark280, template246, [
       (EN.Certificate.SharedKeys.v39652, maskMove453), (EN.Certificate.SharedKeys.v40725,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 281), mark82, mark281, template246, [
       (EN.Certificate.SharedKeys.v39658, maskMove453), (EN.Certificate.SharedKeys.v40730,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 282), mark82, mark282, template246, [
       (EN.Certificate.SharedKeys.v39653, maskMove453), (EN.Certificate.SharedKeys.v40726,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 283), mark82, mark283, template246, [
       (EN.Certificate.SharedKeys.v39654, maskMove453), (EN.Certificate.SharedKeys.v40727,
       maskMove970)]⟩,
     ⟨(blockIndex 82), (blockIndex 284), mark82, mark284, template247, [
       (EN.Certificate.SharedKeys.v39714, maskMove456), (EN.Certificate.SharedKeys.v40772,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 285), mark82, mark285, template247, [
       (EN.Certificate.SharedKeys.v39726, maskMove456), (EN.Certificate.SharedKeys.v40781,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 286), mark82, mark286, template247, [
       (EN.Certificate.SharedKeys.v39737, maskMove456), (EN.Certificate.SharedKeys.v40790,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 287), mark82, mark287, template247, [
       (EN.Certificate.SharedKeys.v39756, maskMove456), (EN.Certificate.SharedKeys.v40800,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 288), mark82, mark288, template247, [
       (EN.Certificate.SharedKeys.v39701, maskMove456), (EN.Certificate.SharedKeys.v40762,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 289), mark82, mark289, template247, [
       (EN.Certificate.SharedKeys.v39760, maskMove456), (EN.Certificate.SharedKeys.v40804,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 290), mark82, mark290, template247, [
       (EN.Certificate.SharedKeys.v39761, maskMove456), (EN.Certificate.SharedKeys.v40805,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 291), mark82, mark291, template247, [
       (EN.Certificate.SharedKeys.v39757, maskMove456), (EN.Certificate.SharedKeys.v40801,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 292), mark82, mark292, template247, [
       (EN.Certificate.SharedKeys.v39763, maskMove456), (EN.Certificate.SharedKeys.v40806,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 293), mark82, mark293, template247, [
       (EN.Certificate.SharedKeys.v39758, maskMove456), (EN.Certificate.SharedKeys.v40802,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 294), mark82, mark294, template247, [
       (EN.Certificate.SharedKeys.v39759, maskMove456), (EN.Certificate.SharedKeys.v40803,
       maskMove973)]⟩,
     ⟨(blockIndex 82), (blockIndex 316), mark82, mark316, template250, [
       (EN.Certificate.SharedKeys.v40204, maskMove492), (EN.Certificate.SharedKeys.v40837,
       maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 318), mark82, mark318, template250, [
       (EN.Certificate.SharedKeys.v40216, maskMove492), (EN.Certificate.SharedKeys.v40847,
       maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 319), mark82, mark319, template250, [
       (EN.Certificate.SharedKeys.v40231, maskMove492), (EN.Certificate.SharedKeys.v40854,
       maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 320), mark82, mark320, template250, [
       (EN.Certificate.SharedKeys.v40235, maskMove492), (EN.Certificate.SharedKeys.v40856,
       maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 321), mark82, mark321, template250, [
       (EN.Certificate.SharedKeys.v40236, maskMove492), (EN.Certificate.SharedKeys.v40857,
       maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 322), mark82, mark322, template250, [
       (EN.Certificate.SharedKeys.v40232, maskMove492), (EN.Certificate.SharedKeys.v40841,
       maskMove1025)]⟩,
     ⟨(blockIndex 82), (blockIndex 325), mark82, mark325, template250, [
       (EN.Certificate.SharedKeys.v40233, maskMove492), (EN.Certificate.SharedKeys.v40850,
       maskMove1025)]⟩] (by checked_rfl)

end Representatives6976

namespace Representatives7008


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 326), mark82, mark326, template250, [
      (EN.Certificate.SharedKeys.v40234, maskMove492), (EN.Certificate.SharedKeys.v40855,
      maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 327), mark82, mark327, template251, [
       (EN.Certificate.SharedKeys.v40280, maskMove500), (EN.Certificate.SharedKeys.v40873,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 329), mark82, mark329, template251, [
       (EN.Certificate.SharedKeys.v40292, maskMove500), (EN.Certificate.SharedKeys.v40883,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 330), mark82, mark330, template251, [
       (EN.Certificate.SharedKeys.v40307, maskMove500), (EN.Certificate.SharedKeys.v40890,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 331), mark82, mark331, template251, [
       (EN.Certificate.SharedKeys.v40269, maskMove500), (EN.Certificate.SharedKeys.v40867,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 332), mark82, mark332, template251, [
       (EN.Certificate.SharedKeys.v40311, maskMove500), (EN.Certificate.SharedKeys.v40892,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 333), mark82, mark333, template251, [
       (EN.Certificate.SharedKeys.v40312, maskMove500), (EN.Certificate.SharedKeys.v40893,
       maskMove1031)]⟩,
     ⟨(blockIndex 82), (blockIndex 334), mark82, mark334, template251, [
       (EN.Certificate.SharedKeys.v40308, maskMove500), (EN.Certificate.SharedKeys.v40877,
       maskMove1035)]⟩,
     ⟨(blockIndex 82), (blockIndex 337), mark82, mark337, template251, [
       (EN.Certificate.SharedKeys.v40309, maskMove500), (EN.Certificate.SharedKeys.v40886,
       maskMove1035)]⟩,
     ⟨(blockIndex 82), (blockIndex 338), mark82, mark338, template251, [
       (EN.Certificate.SharedKeys.v40310, maskMove500), (EN.Certificate.SharedKeys.v40891,
       maskMove1031)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template230, [
       (EN.Certificate.SharedKeys.v21076, maskMove193), (EN.Certificate.SharedKeys.v31258,
       maskMove713)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), mark83, mark84, template230, [
       (EN.Certificate.SharedKeys.v21078, maskMove190), (EN.Certificate.SharedKeys.v31261,
       maskMove713)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), mark83, mark85, template230, [
       (EN.Certificate.SharedKeys.v21080, maskMove190), (EN.Certificate.SharedKeys.v31264,
       maskMove713)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), mark83, mark86, template230, [
       (EN.Certificate.SharedKeys.v21080, maskMove192), (EN.Certificate.SharedKeys.v31263,
       maskMove713)]⟩,
     ⟨(blockIndex 83), (blockIndex 126), mark83, mark126, template231, [
       (EN.Certificate.SharedKeys.v27260, maskMove219), (EN.Certificate.SharedKeys.v36991,
       maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 127), mark83, mark127, template231, [
       (EN.Certificate.SharedKeys.v27263, maskMove220), (EN.Certificate.SharedKeys.v36995,
       maskMove739)]⟩,
     ⟨(blockIndex 83), (blockIndex 128), mark83, mark128, template231, [
       (EN.Certificate.SharedKeys.v27262, maskMove220), (EN.Certificate.SharedKeys.v36994,
       maskMove739)]⟩,
     ⟨(blockIndex 83), (blockIndex 129), mark83, mark129, template231, [
       (EN.Certificate.SharedKeys.v27265, maskMove220), (EN.Certificate.SharedKeys.v36995,
       maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 130), mark83, mark130, template231, [
       (EN.Certificate.SharedKeys.v27266, maskMove220), (EN.Certificate.SharedKeys.v36997,
       maskMove739)]⟩,
     ⟨(blockIndex 83), (blockIndex 131), mark83, mark131, template231, [
       (EN.Certificate.SharedKeys.v27267, maskMove220), (EN.Certificate.SharedKeys.v36997,
       maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), mark83, mark151, template233, [
       (EN.Certificate.SharedKeys.v31098, maskMove265), (EN.Certificate.SharedKeys.v38067,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), mark83, mark153, template233, [
       (EN.Certificate.SharedKeys.v31109, maskMove265), (EN.Certificate.SharedKeys.v38076,
       maskMove778)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), mark83, mark154, template233, [
       (EN.Certificate.SharedKeys.v31117, maskMove265), (EN.Certificate.SharedKeys.v38077,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), mark83, mark155, template233, [
       (EN.Certificate.SharedKeys.v31118, maskMove265), (EN.Certificate.SharedKeys.v38078,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), mark83, mark156, template233, [
       (EN.Certificate.SharedKeys.v31119, maskMove265), (EN.Certificate.SharedKeys.v38081,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), mark83, mark157, template233, [
       (EN.Certificate.SharedKeys.v31120, maskMove265), (EN.Certificate.SharedKeys.v38079,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), mark83, mark160, template233, [
       (EN.Certificate.SharedKeys.v31122, maskMove265), (EN.Certificate.SharedKeys.v38083,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), mark83, mark161, template234, [
       (EN.Certificate.SharedKeys.v31249, maskMove271), (EN.Certificate.SharedKeys.v38108,
       maskMove788)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), mark83, mark163, template234, [
       (EN.Certificate.SharedKeys.v31259, maskMove271), (EN.Certificate.SharedKeys.v38115,
       maskMove787)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), mark83, mark164, template234, [
       (EN.Certificate.SharedKeys.v31267, maskMove271), (EN.Certificate.SharedKeys.v38116,
       maskMove788)]⟩,
     ⟨(blockIndex 83), (blockIndex 165), mark83, mark165, template234, [
       (EN.Certificate.SharedKeys.v31259, maskMove272), (EN.Certificate.SharedKeys.v38108,
       maskMove794)]⟩,
     ⟨(blockIndex 83), (blockIndex 166), mark83, mark166, template234, [
       (EN.Certificate.SharedKeys.v31268, maskMove271), (EN.Certificate.SharedKeys.v38117,
       maskMove788)]⟩] (by checked_rfl)

end Representatives7008

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7040


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 167), mark83, mark167, template234, [
      (EN.Certificate.SharedKeys.v31269, maskMove271), (EN.Certificate.SharedKeys.v38119,
      maskMove788)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), mark83, mark168, template234, [
       (EN.Certificate.SharedKeys.v31269, maskMove272), (EN.Certificate.SharedKeys.v38117,
       maskMove790)]⟩,
     ⟨(blockIndex 83), (blockIndex 171), mark83, mark171, template234, [
       (EN.Certificate.SharedKeys.v31271, maskMove271), (EN.Certificate.SharedKeys.v38119,
       maskMove794)]⟩,
     ⟨(blockIndex 83), (blockIndex 172), mark83, mark172, template235, [
       (EN.Certificate.SharedKeys.v09370, maskMove32)]⟩,
     ⟨(blockIndex 83), (blockIndex 173), mark83, mark173, template236, [
       (EN.Certificate.SharedKeys.v34753, maskMove315), (EN.Certificate.SharedKeys.v38612,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 176), mark83, mark176, template235, [
       (EN.Certificate.SharedKeys.v09409, maskMove31)]⟩,
     ⟨(blockIndex 83), (blockIndex 177), mark83, mark177, template236, [
       (EN.Certificate.SharedKeys.v34764, maskMove314), (EN.Certificate.SharedKeys.v38623,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 178), mark83, mark178, template235, [
       (EN.Certificate.SharedKeys.v09414, maskMove32)]⟩,
     ⟨(blockIndex 83), (blockIndex 179), mark83, mark179, template236, [
       (EN.Certificate.SharedKeys.v34759, maskMove315), (EN.Certificate.SharedKeys.v38624,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 180), mark83, mark180, template235, [
       (EN.Certificate.SharedKeys.v09420, maskMove32)]⟩,
     ⟨(blockIndex 83), (blockIndex 181), mark83, mark181, template236, [
       (EN.Certificate.SharedKeys.v34765, maskMove315), (EN.Certificate.SharedKeys.v38627,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 182), mark83, mark182, template235, [
       (EN.Certificate.SharedKeys.v09433, maskMove32)]⟩,
     ⟨(blockIndex 83), (blockIndex 183), mark83, mark183, template236, [
       (EN.Certificate.SharedKeys.v34767, maskMove315), (EN.Certificate.SharedKeys.v38629,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 186), mark83, mark186, template236, [
       (EN.Certificate.SharedKeys.v34768, maskMove315), (EN.Certificate.SharedKeys.v38626,
       maskMove849)]⟩,
     ⟨(blockIndex 83), (blockIndex 187), mark83, mark187, template237, [
       (EN.Certificate.SharedKeys.v34837, maskMove323), (EN.Certificate.SharedKeys.v38673,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 189), mark83, mark189, template237, [
       (EN.Certificate.SharedKeys.v34849, maskMove321), (EN.Certificate.SharedKeys.v38684,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 190), mark83, mark190, template237, [
       (EN.Certificate.SharedKeys.v34844, maskMove323), (EN.Certificate.SharedKeys.v38685,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 191), mark83, mark191, template237, [
       (EN.Certificate.SharedKeys.v34844, maskMove324), (EN.Certificate.SharedKeys.v38663,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 192), mark83, mark192, template237, [
       (EN.Certificate.SharedKeys.v34850, maskMove323), (EN.Certificate.SharedKeys.v38688,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 193), mark83, mark193, template237, [
       (EN.Certificate.SharedKeys.v34852, maskMove323), (EN.Certificate.SharedKeys.v38690,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 195), mark83, mark195, template237, [
       (EN.Certificate.SharedKeys.v34853, maskMove323), (EN.Certificate.SharedKeys.v38687,
       maskMove853)]⟩,
     ⟨(blockIndex 83), (blockIndex 196), mark83, mark196, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove329), (EN.Certificate.SharedKeys.v39607,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 197), mark83, mark197, template238, [
       (EN.Certificate.SharedKeys.v35227, maskMove329), (EN.Certificate.SharedKeys.v39619,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 198), mark83, mark198, template238, [
       (EN.Certificate.SharedKeys.v35240, maskMove328), (EN.Certificate.SharedKeys.v39631,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 199), mark83, mark199, template238, [
       (EN.Certificate.SharedKeys.v35234, maskMove329), (EN.Certificate.SharedKeys.v39632,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 200), mark83, mark200, template238, [
       (EN.Certificate.SharedKeys.v35230, maskMove331), (EN.Certificate.SharedKeys.v39636,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 201), mark83, mark201, template238, [
       (EN.Certificate.SharedKeys.v35242, maskMove329), (EN.Certificate.SharedKeys.v39638,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 202), mark83, mark202, template238, [
       (EN.Certificate.SharedKeys.v35236, maskMove331), (EN.Certificate.SharedKeys.v39633,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 203), mark83, mark203, template238, [
       (EN.Certificate.SharedKeys.v35244, maskMove329), (EN.Certificate.SharedKeys.v39640,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 204), mark83, mark204, template238, [
       (EN.Certificate.SharedKeys.v35245, maskMove329), (EN.Certificate.SharedKeys.v39635,
       maskMove856)]⟩,
     ⟨(blockIndex 83), (blockIndex 205), mark83, mark205, template239, [
       (EN.Certificate.SharedKeys.v35398, maskMove334), (EN.Certificate.SharedKeys.v39712,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 206), mark83, mark206, template239, [
       (EN.Certificate.SharedKeys.v35407, maskMove334), (EN.Certificate.SharedKeys.v39724,
       maskMove858)]⟩] (by checked_rfl)

end Representatives7040

namespace Representatives7072


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 207), mark83, mark207, template239, [
      (EN.Certificate.SharedKeys.v35429, maskMove333), (EN.Certificate.SharedKeys.v39736,
      maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 208), mark83, mark208, template239, [
       (EN.Certificate.SharedKeys.v35422, maskMove334), (EN.Certificate.SharedKeys.v39737,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 209), mark83, mark209, template239, [
       (EN.Certificate.SharedKeys.v35415, maskMove334), (EN.Certificate.SharedKeys.v39699,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 210), mark83, mark210, template239, [
       (EN.Certificate.SharedKeys.v35430, maskMove334), (EN.Certificate.SharedKeys.v39741,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 211), mark83, mark211, template239, [
       (EN.Certificate.SharedKeys.v35433, maskMove334), (EN.Certificate.SharedKeys.v39743,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 212), mark83, mark212, template239, [
       (EN.Certificate.SharedKeys.v35431, maskMove334), (EN.Certificate.SharedKeys.v39738,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 213), mark83, mark213, template239, [
       (EN.Certificate.SharedKeys.v35435, maskMove334), (EN.Certificate.SharedKeys.v39745,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 214), mark83, mark214, template239, [
       (EN.Certificate.SharedKeys.v35436, maskMove334), (EN.Certificate.SharedKeys.v39740,
       maskMove858)]⟩,
     ⟨(blockIndex 83), (blockIndex 234), mark83, mark234, template242, [
       (EN.Certificate.SharedKeys.v35963, maskMove359), (EN.Certificate.SharedKeys.v40202,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 236), mark83, mark236, template242, [
       (EN.Certificate.SharedKeys.v35977, maskMove358), (EN.Certificate.SharedKeys.v40215,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 237), mark83, mark237, template242, [
       (EN.Certificate.SharedKeys.v35971, maskMove359), (EN.Certificate.SharedKeys.v40216,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 238), mark83, mark238, template242, [
       (EN.Certificate.SharedKeys.v35978, maskMove359), (EN.Certificate.SharedKeys.v40220,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 239), mark83, mark239, template242, [
       (EN.Certificate.SharedKeys.v35981, maskMove359), (EN.Certificate.SharedKeys.v40222,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 240), mark83, mark240, template242, [
       (EN.Certificate.SharedKeys.v35979, maskMove359), (EN.Certificate.SharedKeys.v40217,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 243), mark83, mark243, template242, [
       (EN.Certificate.SharedKeys.v35982, maskMove359), (EN.Certificate.SharedKeys.v40219,
       maskMove883)]⟩,
     ⟨(blockIndex 83), (blockIndex 244), mark83, mark244, template243, [
       (EN.Certificate.SharedKeys.v36098, maskMove365), (EN.Certificate.SharedKeys.v40278,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 246), mark83, mark246, template243, [
       (EN.Certificate.SharedKeys.v36119, maskMove364), (EN.Certificate.SharedKeys.v40291,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 247), mark83, mark247, template243, [
       (EN.Certificate.SharedKeys.v36113, maskMove365), (EN.Certificate.SharedKeys.v40292,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 248), mark83, mark248, template243, [
       (EN.Certificate.SharedKeys.v36107, maskMove365), (EN.Certificate.SharedKeys.v40267,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 249), mark83, mark249, template243, [
       (EN.Certificate.SharedKeys.v36120, maskMove365), (EN.Certificate.SharedKeys.v40296,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 250), mark83, mark250, template243, [
       (EN.Certificate.SharedKeys.v36123, maskMove365), (EN.Certificate.SharedKeys.v40298,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 251), mark83, mark251, template243, [
       (EN.Certificate.SharedKeys.v36121, maskMove365), (EN.Certificate.SharedKeys.v40293,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 254), mark83, mark254, template243, [
       (EN.Certificate.SharedKeys.v36124, maskMove365), (EN.Certificate.SharedKeys.v40295,
       maskMove889)]⟩,
     ⟨(blockIndex 83), (blockIndex 255), mark83, mark255, template244, [
       (EN.Certificate.SharedKeys.v38613, maskMove446), (EN.Certificate.SharedKeys.v40468,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 257), mark83, mark257, template244, [
       (EN.Certificate.SharedKeys.v38623, maskMove446), (EN.Certificate.SharedKeys.v40476,
       maskMove959)]⟩,
     ⟨(blockIndex 83), (blockIndex 258), mark83, mark258, template244, [
       (EN.Certificate.SharedKeys.v38631, maskMove446), (EN.Certificate.SharedKeys.v40477,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 259), mark83, mark259, template244, [
       (EN.Certificate.SharedKeys.v38634, maskMove446), (EN.Certificate.SharedKeys.v40481,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 260), mark83, mark260, template244, [
       (EN.Certificate.SharedKeys.v38635, maskMove446), (EN.Certificate.SharedKeys.v40483,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 262), mark83, mark262, template244, [
       (EN.Certificate.SharedKeys.v38632, maskMove446), (EN.Certificate.SharedKeys.v40479,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 263), mark83, mark263, template244, [
       (EN.Certificate.SharedKeys.v38633, maskMove446), (EN.Certificate.SharedKeys.v40480,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 264), mark83, mark264, template245, [
       (EN.Certificate.SharedKeys.v38674, maskMove450), (EN.Certificate.SharedKeys.v40514,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 266), mark83, mark266, template245, [
       (EN.Certificate.SharedKeys.v38684, maskMove450), (EN.Certificate.SharedKeys.v40522,
       maskMove965)]⟩] (by checked_rfl)

end Representatives7072

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7104


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 267), mark83, mark267, template245, [
      (EN.Certificate.SharedKeys.v38692, maskMove450), (EN.Certificate.SharedKeys.v40523,
      maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 268), mark83, mark268, template245, [
       (EN.Certificate.SharedKeys.v38664, maskMove450), (EN.Certificate.SharedKeys.v40506,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 269), mark83, mark269, template245, [
       (EN.Certificate.SharedKeys.v38695, maskMove450), (EN.Certificate.SharedKeys.v40527,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 270), mark83, mark270, template245, [
       (EN.Certificate.SharedKeys.v38696, maskMove450), (EN.Certificate.SharedKeys.v40529,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 272), mark83, mark272, template245, [
       (EN.Certificate.SharedKeys.v38693, maskMove450), (EN.Certificate.SharedKeys.v40525,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 273), mark83, mark273, template245, [
       (EN.Certificate.SharedKeys.v38694, maskMove450), (EN.Certificate.SharedKeys.v40526,
       maskMove966)]⟩,
     ⟨(blockIndex 83), (blockIndex 274), mark83, mark274, template246, [
       (EN.Certificate.SharedKeys.v39608, maskMove453), (EN.Certificate.SharedKeys.v40695,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 275), mark83, mark275, template246, [
       (EN.Certificate.SharedKeys.v39620, maskMove453), (EN.Certificate.SharedKeys.v40704,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 276), mark83, mark276, template246, [
       (EN.Certificate.SharedKeys.v39631, maskMove453), (EN.Certificate.SharedKeys.v40713,
       maskMove970)]⟩,
     ⟨(blockIndex 83), (blockIndex 277), mark83, mark277, template246, [
       (EN.Certificate.SharedKeys.v39642, maskMove453), (EN.Certificate.SharedKeys.v40714,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 278), mark83, mark278, template246, [
       (EN.Certificate.SharedKeys.v39646, maskMove453), (EN.Certificate.SharedKeys.v40719,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 279), mark83, mark279, template246, [
       (EN.Certificate.SharedKeys.v39647, maskMove453), (EN.Certificate.SharedKeys.v40721,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 280), mark83, mark280, template246, [
       (EN.Certificate.SharedKeys.v39643, maskMove453), (EN.Certificate.SharedKeys.v40715,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 281), mark83, mark281, template246, [
       (EN.Certificate.SharedKeys.v39649, maskMove453), (EN.Certificate.SharedKeys.v40723,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 282), mark83, mark282, template246, [
       (EN.Certificate.SharedKeys.v39644, maskMove453), (EN.Certificate.SharedKeys.v40717,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 283), mark83, mark283, template246, [
       (EN.Certificate.SharedKeys.v39645, maskMove453), (EN.Certificate.SharedKeys.v40718,
       maskMove971)]⟩,
     ⟨(blockIndex 83), (blockIndex 284), mark83, mark284, template247, [
       (EN.Certificate.SharedKeys.v39713, maskMove456), (EN.Certificate.SharedKeys.v40771,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 285), mark83, mark285, template247, [
       (EN.Certificate.SharedKeys.v39725, maskMove456), (EN.Certificate.SharedKeys.v40780,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 286), mark83, mark286, template247, [
       (EN.Certificate.SharedKeys.v39736, maskMove456), (EN.Certificate.SharedKeys.v40789,
       maskMove973)]⟩,
     ⟨(blockIndex 83), (blockIndex 287), mark83, mark287, template247, [
       (EN.Certificate.SharedKeys.v39747, maskMove456), (EN.Certificate.SharedKeys.v40790,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 288), mark83, mark288, template247, [
       (EN.Certificate.SharedKeys.v39700, maskMove456), (EN.Certificate.SharedKeys.v40761,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 289), mark83, mark289, template247, [
       (EN.Certificate.SharedKeys.v39751, maskMove456), (EN.Certificate.SharedKeys.v40795,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 290), mark83, mark290, template247, [
       (EN.Certificate.SharedKeys.v39752, maskMove456), (EN.Certificate.SharedKeys.v40797,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 291), mark83, mark291, template247, [
       (EN.Certificate.SharedKeys.v39748, maskMove456), (EN.Certificate.SharedKeys.v40791,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 292), mark83, mark292, template247, [
       (EN.Certificate.SharedKeys.v39754, maskMove456), (EN.Certificate.SharedKeys.v40799,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 293), mark83, mark293, template247, [
       (EN.Certificate.SharedKeys.v39749, maskMove456), (EN.Certificate.SharedKeys.v40793,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 294), mark83, mark294, template247, [
       (EN.Certificate.SharedKeys.v39750, maskMove456), (EN.Certificate.SharedKeys.v40794,
       maskMove974)]⟩,
     ⟨(blockIndex 83), (blockIndex 316), mark83, mark316, template250, [
       (EN.Certificate.SharedKeys.v40203, maskMove492), (EN.Certificate.SharedKeys.v40836,
       maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 318), mark83, mark318, template250, [
       (EN.Certificate.SharedKeys.v40215, maskMove492), (EN.Certificate.SharedKeys.v40846,
       maskMove1021)]⟩,
     ⟨(blockIndex 83), (blockIndex 319), mark83, mark319, template250, [
       (EN.Certificate.SharedKeys.v40224, maskMove492), (EN.Certificate.SharedKeys.v40847,
       maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 320), mark83, mark320, template250, [
       (EN.Certificate.SharedKeys.v40228, maskMove492), (EN.Certificate.SharedKeys.v40851,
       maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 321), mark83, mark321, template250, [
       (EN.Certificate.SharedKeys.v40229, maskMove492), (EN.Certificate.SharedKeys.v40853,
       maskMove1022)]⟩] (by checked_rfl)

end Representatives7104

namespace Representatives7136


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 322), mark83, mark322, template250, [
      (EN.Certificate.SharedKeys.v40225, maskMove492), (EN.Certificate.SharedKeys.v40840,
      maskMove1026)]⟩,
     ⟨(blockIndex 83), (blockIndex 325), mark83, mark325, template250, [
       (EN.Certificate.SharedKeys.v40226, maskMove492), (EN.Certificate.SharedKeys.v40849,
       maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 326), mark83, mark326, template250, [
       (EN.Certificate.SharedKeys.v40227, maskMove492), (EN.Certificate.SharedKeys.v40850,
       maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 327), mark83, mark327, template251, [
       (EN.Certificate.SharedKeys.v40279, maskMove500), (EN.Certificate.SharedKeys.v40872,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 329), mark83, mark329, template251, [
       (EN.Certificate.SharedKeys.v40291, maskMove500), (EN.Certificate.SharedKeys.v40882,
       maskMove1031)]⟩,
     ⟨(blockIndex 83), (blockIndex 330), mark83, mark330, template251, [
       (EN.Certificate.SharedKeys.v40300, maskMove500), (EN.Certificate.SharedKeys.v40883,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 331), mark83, mark331, template251, [
       (EN.Certificate.SharedKeys.v40268, maskMove500), (EN.Certificate.SharedKeys.v40866,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 332), mark83, mark332, template251, [
       (EN.Certificate.SharedKeys.v40304, maskMove500), (EN.Certificate.SharedKeys.v40887,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 333), mark83, mark333, template251, [
       (EN.Certificate.SharedKeys.v40305, maskMove500), (EN.Certificate.SharedKeys.v40889,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 334), mark83, mark334, template251, [
       (EN.Certificate.SharedKeys.v40301, maskMove500), (EN.Certificate.SharedKeys.v40876,
       maskMove1036)]⟩,
     ⟨(blockIndex 83), (blockIndex 337), mark83, mark337, template251, [
       (EN.Certificate.SharedKeys.v40302, maskMove500), (EN.Certificate.SharedKeys.v40885,
       maskMove1032)]⟩,
     ⟨(blockIndex 83), (blockIndex 338), mark83, mark338, template251, [
       (EN.Certificate.SharedKeys.v40303, maskMove500), (EN.Certificate.SharedKeys.v40886,
       maskMove1032)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), mark84, mark84, template230, [
       (EN.Certificate.SharedKeys.v21084, maskMove188), (EN.Certificate.SharedKeys.v31277,
       maskMove713)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), mark84, mark85, template230, [
       (EN.Certificate.SharedKeys.v21085, maskMove188), (EN.Certificate.SharedKeys.v31279,
       maskMove713)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), mark84, mark86, template230, [
       (EN.Certificate.SharedKeys.v21085, maskMove191), (EN.Certificate.SharedKeys.v31278,
       maskMove714)]⟩,
     ⟨(blockIndex 84), (blockIndex 127), mark84, mark127, template231, [
       (EN.Certificate.SharedKeys.v27274, maskMove219), (EN.Certificate.SharedKeys.v37001,
       maskMove736)]⟩,
     ⟨(blockIndex 84), (blockIndex 128), mark84, mark128, template231, [
       (EN.Certificate.SharedKeys.v27275, maskMove219), (EN.Certificate.SharedKeys.v37003,
       maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 129), mark84, mark129, template231, [
       (EN.Certificate.SharedKeys.v27276, maskMove219), (EN.Certificate.SharedKeys.v37002,
       maskMove736)]⟩,
     ⟨(blockIndex 84), (blockIndex 130), mark84, mark130, template231, [
       (EN.Certificate.SharedKeys.v27278, maskMove219), (EN.Certificate.SharedKeys.v37004,
       maskMove736)]⟩,
     ⟨(blockIndex 84), (blockIndex 131), mark84, mark131, template231, [
       (EN.Certificate.SharedKeys.v27280, maskMove219), (EN.Certificate.SharedKeys.v37005,
       maskMove736)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), mark84, mark151, template233, [
       (EN.Certificate.SharedKeys.v31100, maskMove265), (EN.Certificate.SharedKeys.v38069,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), mark84, mark153, template233, [
       (EN.Certificate.SharedKeys.v31111, maskMove265), (EN.Certificate.SharedKeys.v38078,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 154), mark84, mark154, template233, [
       (EN.Certificate.SharedKeys.v31124, maskMove265), (EN.Certificate.SharedKeys.v38085,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 155), mark84, mark155, template233, [
       (EN.Certificate.SharedKeys.v31129, maskMove265), (EN.Certificate.SharedKeys.v38089,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), mark84, mark156, template233, [
       (EN.Certificate.SharedKeys.v31130, maskMove265), (EN.Certificate.SharedKeys.v38091,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), mark84, mark157, template233, [
       (EN.Certificate.SharedKeys.v31131, maskMove265), (EN.Certificate.SharedKeys.v38090,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), mark84, mark160, template233, [
       (EN.Certificate.SharedKeys.v31133, maskMove265), (EN.Certificate.SharedKeys.v38092,
       maskMove778)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), mark84, mark161, template234, [
       (EN.Certificate.SharedKeys.v31251, maskMove271), (EN.Certificate.SharedKeys.v38110,
       maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 163), mark84, mark163, template234, [
       (EN.Certificate.SharedKeys.v31261, maskMove271), (EN.Certificate.SharedKeys.v38117,
       maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), mark84, mark164, template234, [
       (EN.Certificate.SharedKeys.v31273, maskMove271), (EN.Certificate.SharedKeys.v38121,
       maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 165), mark84, mark165, template234, [
       (EN.Certificate.SharedKeys.v31261, maskMove272), (EN.Certificate.SharedKeys.v38112,
       maskMove793)]⟩,
     ⟨(blockIndex 84), (blockIndex 166), mark84, mark166, template234, [
       (EN.Certificate.SharedKeys.v31277, maskMove271), (EN.Certificate.SharedKeys.v38123,
       maskMove787)]⟩] (by checked_rfl)

end Representatives7136

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7168


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 167), mark84, mark167, template234, [
      (EN.Certificate.SharedKeys.v31278, maskMove271), (EN.Certificate.SharedKeys.v38125,
      maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 168), mark84, mark168, template234, [
       (EN.Certificate.SharedKeys.v31278, maskMove272), (EN.Certificate.SharedKeys.v38124,
       maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 171), mark84, mark171, template234, [
       (EN.Certificate.SharedKeys.v31280, maskMove271), (EN.Certificate.SharedKeys.v38126,
       maskMove787)]⟩,
     ⟨(blockIndex 84), (blockIndex 172), mark84, mark172, template235, [
       (EN.Certificate.SharedKeys.v09383, maskMove31)]⟩,
     ⟨(blockIndex 84), (blockIndex 173), mark84, mark173, template236, [
       (EN.Certificate.SharedKeys.v34754, maskMove314), (EN.Certificate.SharedKeys.v38617,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 176), mark84, mark176, template235, [
       (EN.Certificate.SharedKeys.v09420, maskMove31)]⟩,
     ⟨(blockIndex 84), (blockIndex 177), mark84, mark177, template236, [
       (EN.Certificate.SharedKeys.v34765, maskMove314), (EN.Certificate.SharedKeys.v38634,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 178), mark84, mark178, template235, [
       (EN.Certificate.SharedKeys.v09445, maskMove31)]⟩,
     ⟨(blockIndex 84), (blockIndex 179), mark84, mark179, template236, [
       (EN.Certificate.SharedKeys.v34760, maskMove314), (EN.Certificate.SharedKeys.v38640,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 180), mark84, mark180, template235, [
       (EN.Certificate.SharedKeys.v09457, maskMove31)]⟩,
     ⟨(blockIndex 84), (blockIndex 181), mark84, mark181, template236, [
       (EN.Certificate.SharedKeys.v34769, maskMove314), (EN.Certificate.SharedKeys.v38652,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 182), mark84, mark182, template235, [
       (EN.Certificate.SharedKeys.v09462, maskMove31)]⟩,
     ⟨(blockIndex 84), (blockIndex 183), mark84, mark183, template236, [
       (EN.Certificate.SharedKeys.v34770, maskMove314), (EN.Certificate.SharedKeys.v38654,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 186), mark84, mark186, template236, [
       (EN.Certificate.SharedKeys.v34771, maskMove314), (EN.Certificate.SharedKeys.v38649,
       maskMove849)]⟩,
     ⟨(blockIndex 84), (blockIndex 187), mark84, mark187, template237, [
       (EN.Certificate.SharedKeys.v34838, maskMove321), (EN.Certificate.SharedKeys.v38678,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 189), mark84, mark189, template237, [
       (EN.Certificate.SharedKeys.v34850, maskMove321), (EN.Certificate.SharedKeys.v38695,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 190), mark84, mark190, template237, [
       (EN.Certificate.SharedKeys.v34845, maskMove321), (EN.Certificate.SharedKeys.v38701,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 191), mark84, mark191, template237, [
       (EN.Certificate.SharedKeys.v34845, maskMove322), (EN.Certificate.SharedKeys.v38668,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 192), mark84, mark192, template237, [
       (EN.Certificate.SharedKeys.v34854, maskMove321), (EN.Certificate.SharedKeys.v38713,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 193), mark84, mark193, template237, [
       (EN.Certificate.SharedKeys.v34855, maskMove321), (EN.Certificate.SharedKeys.v38715,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 195), mark84, mark195, template237, [
       (EN.Certificate.SharedKeys.v34856, maskMove321), (EN.Certificate.SharedKeys.v38710,
       maskMove853)]⟩,
     ⟨(blockIndex 84), (blockIndex 196), mark84, mark196, template238, [
       (EN.Certificate.SharedKeys.v35220, maskMove330), (EN.Certificate.SharedKeys.v39613,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 197), mark84, mark197, template238, [
       (EN.Certificate.SharedKeys.v35228, maskMove328), (EN.Certificate.SharedKeys.v39625,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 198), mark84, mark198, template238, [
       (EN.Certificate.SharedKeys.v35230, maskMove330), (EN.Certificate.SharedKeys.v39646,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 199), mark84, mark199, template238, [
       (EN.Certificate.SharedKeys.v35229, maskMove330), (EN.Certificate.SharedKeys.v39655,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 200), mark84, mark200, template238, [
       (EN.Certificate.SharedKeys.v35225, maskMove330), (EN.Certificate.SharedKeys.v39681,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 201), mark84, mark201, template238, [
       (EN.Certificate.SharedKeys.v35227, maskMove330), (EN.Certificate.SharedKeys.v39683,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 202), mark84, mark202, template238, [
       (EN.Certificate.SharedKeys.v35226, maskMove330), (EN.Certificate.SharedKeys.v39663,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 203), mark84, mark203, template238, [
       (EN.Certificate.SharedKeys.v35231, maskMove330), (EN.Certificate.SharedKeys.v39685,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 204), mark84, mark204, template238, [
       (EN.Certificate.SharedKeys.v35232, maskMove330), (EN.Certificate.SharedKeys.v39676,
       maskMove856)]⟩,
     ⟨(blockIndex 84), (blockIndex 205), mark84, mark205, template239, [
       (EN.Certificate.SharedKeys.v35399, maskMove333), (EN.Certificate.SharedKeys.v39718,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 206), mark84, mark206, template239, [
       (EN.Certificate.SharedKeys.v35408, maskMove333), (EN.Certificate.SharedKeys.v39730,
       maskMove858)]⟩] (by checked_rfl)

end Representatives7168

namespace Representatives7200


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 207), mark84, mark207, template239, [
      (EN.Certificate.SharedKeys.v35430, maskMove333), (EN.Certificate.SharedKeys.v39751,
      maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 208), mark84, mark208, template239, [
       (EN.Certificate.SharedKeys.v35423, maskMove333), (EN.Certificate.SharedKeys.v39760,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 209), mark84, mark209, template239, [
       (EN.Certificate.SharedKeys.v35416, maskMove333), (EN.Certificate.SharedKeys.v39705,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 210), mark84, mark210, template239, [
       (EN.Certificate.SharedKeys.v35437, maskMove333), (EN.Certificate.SharedKeys.v39786,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 211), mark84, mark211, template239, [
       (EN.Certificate.SharedKeys.v35439, maskMove333), (EN.Certificate.SharedKeys.v39788,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 212), mark84, mark212, template239, [
       (EN.Certificate.SharedKeys.v35438, maskMove333), (EN.Certificate.SharedKeys.v39768,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 213), mark84, mark213, template239, [
       (EN.Certificate.SharedKeys.v35440, maskMove333), (EN.Certificate.SharedKeys.v39790,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 214), mark84, mark214, template239, [
       (EN.Certificate.SharedKeys.v35441, maskMove333), (EN.Certificate.SharedKeys.v39781,
       maskMove858)]⟩,
     ⟨(blockIndex 84), (blockIndex 234), mark84, mark234, template242, [
       (EN.Certificate.SharedKeys.v35964, maskMove358), (EN.Certificate.SharedKeys.v40209,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 236), mark84, mark236, template242, [
       (EN.Certificate.SharedKeys.v35978, maskMove358), (EN.Certificate.SharedKeys.v40228,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 237), mark84, mark237, template242, [
       (EN.Certificate.SharedKeys.v35972, maskMove358), (EN.Certificate.SharedKeys.v40235,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 238), mark84, mark238, template242, [
       (EN.Certificate.SharedKeys.v35983, maskMove358), (EN.Certificate.SharedKeys.v40256,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 239), mark84, mark239, template242, [
       (EN.Certificate.SharedKeys.v35985, maskMove358), (EN.Certificate.SharedKeys.v40258,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 240), mark84, mark240, template242, [
       (EN.Certificate.SharedKeys.v35984, maskMove358), (EN.Certificate.SharedKeys.v40242,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 243), mark84, mark243, template242, [
       (EN.Certificate.SharedKeys.v35986, maskMove358), (EN.Certificate.SharedKeys.v40253,
       maskMove883)]⟩,
     ⟨(blockIndex 84), (blockIndex 244), mark84, mark244, template243, [
       (EN.Certificate.SharedKeys.v36099, maskMove364), (EN.Certificate.SharedKeys.v40285,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 246), mark84, mark246, template243, [
       (EN.Certificate.SharedKeys.v36120, maskMove364), (EN.Certificate.SharedKeys.v40304,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 247), mark84, mark247, template243, [
       (EN.Certificate.SharedKeys.v36114, maskMove364), (EN.Certificate.SharedKeys.v40311,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 248), mark84, mark248, template243, [
       (EN.Certificate.SharedKeys.v36108, maskMove364), (EN.Certificate.SharedKeys.v40273,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 249), mark84, mark249, template243, [
       (EN.Certificate.SharedKeys.v36125, maskMove364), (EN.Certificate.SharedKeys.v40332,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 250), mark84, mark250, template243, [
       (EN.Certificate.SharedKeys.v36127, maskMove364), (EN.Certificate.SharedKeys.v40334,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 251), mark84, mark251, template243, [
       (EN.Certificate.SharedKeys.v36126, maskMove364), (EN.Certificate.SharedKeys.v40318,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 254), mark84, mark254, template243, [
       (EN.Certificate.SharedKeys.v36128, maskMove364), (EN.Certificate.SharedKeys.v40329,
       maskMove889)]⟩,
     ⟨(blockIndex 84), (blockIndex 255), mark84, mark255, template244, [
       (EN.Certificate.SharedKeys.v38617, maskMove446), (EN.Certificate.SharedKeys.v40472,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 257), mark84, mark257, template244, [
       (EN.Certificate.SharedKeys.v38627, maskMove446), (EN.Certificate.SharedKeys.v40481,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 258), mark84, mark258, template244, [
       (EN.Certificate.SharedKeys.v38640, maskMove446), (EN.Certificate.SharedKeys.v40487,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 259), mark84, mark259, template244, [
       (EN.Certificate.SharedKeys.v38652, maskMove446), (EN.Certificate.SharedKeys.v40498,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 260), mark84, mark260, template244, [
       (EN.Certificate.SharedKeys.v38653, maskMove446), (EN.Certificate.SharedKeys.v40499,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 262), mark84, mark262, template244, [
       (EN.Certificate.SharedKeys.v38645, maskMove446), (EN.Certificate.SharedKeys.v40492,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 263), mark84, mark263, template244, [
       (EN.Certificate.SharedKeys.v38649, maskMove446), (EN.Certificate.SharedKeys.v40496,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 264), mark84, mark264, template245, [
       (EN.Certificate.SharedKeys.v38678, maskMove450), (EN.Certificate.SharedKeys.v40518,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 266), mark84, mark266, template245, [
       (EN.Certificate.SharedKeys.v38688, maskMove450), (EN.Certificate.SharedKeys.v40527,
       maskMove965)]⟩] (by checked_rfl)

end Representatives7200

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7232


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 267), mark84, mark267, template245, [
      (EN.Certificate.SharedKeys.v38701, maskMove450), (EN.Certificate.SharedKeys.v40533,
      maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 268), mark84, mark268, template245, [
       (EN.Certificate.SharedKeys.v38668, maskMove450), (EN.Certificate.SharedKeys.v40510,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 269), mark84, mark269, template245, [
       (EN.Certificate.SharedKeys.v38713, maskMove450), (EN.Certificate.SharedKeys.v40544,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 270), mark84, mark270, template245, [
       (EN.Certificate.SharedKeys.v38714, maskMove450), (EN.Certificate.SharedKeys.v40545,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 272), mark84, mark272, template245, [
       (EN.Certificate.SharedKeys.v38706, maskMove450), (EN.Certificate.SharedKeys.v40538,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 273), mark84, mark273, template245, [
       (EN.Certificate.SharedKeys.v38710, maskMove450), (EN.Certificate.SharedKeys.v40542,
       maskMove965)]⟩,
     ⟨(blockIndex 84), (blockIndex 274), mark84, mark274, template246, [
       (EN.Certificate.SharedKeys.v39613, maskMove453), (EN.Certificate.SharedKeys.v40700,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 275), mark84, mark275, template246, [
       (EN.Certificate.SharedKeys.v39625, maskMove453), (EN.Certificate.SharedKeys.v40709,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 276), mark84, mark276, template246, [
       (EN.Certificate.SharedKeys.v39636, maskMove453), (EN.Certificate.SharedKeys.v40719,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 277), mark84, mark277, template246, [
       (EN.Certificate.SharedKeys.v39655, maskMove453), (EN.Certificate.SharedKeys.v40728,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 278), mark84, mark278, template246, [
       (EN.Certificate.SharedKeys.v39681, maskMove453), (EN.Certificate.SharedKeys.v40749,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 279), mark84, mark279, template246, [
       (EN.Certificate.SharedKeys.v39682, maskMove453), (EN.Certificate.SharedKeys.v40750,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 280), mark84, mark280, template246, [
       (EN.Certificate.SharedKeys.v39663, maskMove453), (EN.Certificate.SharedKeys.v40734,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 281), mark84, mark281, template246, [
       (EN.Certificate.SharedKeys.v39684, maskMove453), (EN.Certificate.SharedKeys.v40751,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 282), mark84, mark282, template246, [
       (EN.Certificate.SharedKeys.v39670, maskMove453), (EN.Certificate.SharedKeys.v40740,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 283), mark84, mark283, template246, [
       (EN.Certificate.SharedKeys.v39676, maskMove453), (EN.Certificate.SharedKeys.v40746,
       maskMove970)]⟩,
     ⟨(blockIndex 84), (blockIndex 284), mark84, mark284, template247, [
       (EN.Certificate.SharedKeys.v39718, maskMove456), (EN.Certificate.SharedKeys.v40776,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 285), mark84, mark285, template247, [
       (EN.Certificate.SharedKeys.v39730, maskMove456), (EN.Certificate.SharedKeys.v40785,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 286), mark84, mark286, template247, [
       (EN.Certificate.SharedKeys.v39741, maskMove456), (EN.Certificate.SharedKeys.v40795,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 287), mark84, mark287, template247, [
       (EN.Certificate.SharedKeys.v39760, maskMove456), (EN.Certificate.SharedKeys.v40804,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 288), mark84, mark288, template247, [
       (EN.Certificate.SharedKeys.v39705, maskMove456), (EN.Certificate.SharedKeys.v40766,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 289), mark84, mark289, template247, [
       (EN.Certificate.SharedKeys.v39786, maskMove456), (EN.Certificate.SharedKeys.v40825,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 290), mark84, mark290, template247, [
       (EN.Certificate.SharedKeys.v39787, maskMove456), (EN.Certificate.SharedKeys.v40826,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 291), mark84, mark291, template247, [
       (EN.Certificate.SharedKeys.v39768, maskMove456), (EN.Certificate.SharedKeys.v40810,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 292), mark84, mark292, template247, [
       (EN.Certificate.SharedKeys.v39789, maskMove456), (EN.Certificate.SharedKeys.v40827,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 293), mark84, mark293, template247, [
       (EN.Certificate.SharedKeys.v39775, maskMove456), (EN.Certificate.SharedKeys.v40816,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 294), mark84, mark294, template247, [
       (EN.Certificate.SharedKeys.v39781, maskMove456), (EN.Certificate.SharedKeys.v40822,
       maskMove973)]⟩,
     ⟨(blockIndex 84), (blockIndex 316), mark84, mark316, template250, [
       (EN.Certificate.SharedKeys.v40209, maskMove492), (EN.Certificate.SharedKeys.v40842,
       maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 318), mark84, mark318, template250, [
       (EN.Certificate.SharedKeys.v40220, maskMove492), (EN.Certificate.SharedKeys.v40851,
       maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 319), mark84, mark319, template250, [
       (EN.Certificate.SharedKeys.v40235, maskMove492), (EN.Certificate.SharedKeys.v40856,
       maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 320), mark84, mark320, template250, [
       (EN.Certificate.SharedKeys.v40256, maskMove492), (EN.Certificate.SharedKeys.v40858,
       maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 321), mark84, mark321, template250, [
       (EN.Certificate.SharedKeys.v40257, maskMove492), (EN.Certificate.SharedKeys.v40859,
       maskMove1021)]⟩] (by checked_rfl)

end Representatives7232

namespace Representatives7264


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 322), mark84, mark322, template250, [
      (EN.Certificate.SharedKeys.v40242, maskMove492), (EN.Certificate.SharedKeys.v40842,
      maskMove1025)]⟩,
     ⟨(blockIndex 84), (blockIndex 325), mark84, mark325, template250, [
       (EN.Certificate.SharedKeys.v40249, maskMove492), (EN.Certificate.SharedKeys.v40851,
       maskMove1025)]⟩,
     ⟨(blockIndex 84), (blockIndex 326), mark84, mark326, template250, [
       (EN.Certificate.SharedKeys.v40253, maskMove492), (EN.Certificate.SharedKeys.v40856,
       maskMove1025)]⟩,
     ⟨(blockIndex 84), (blockIndex 327), mark84, mark327, template251, [
       (EN.Certificate.SharedKeys.v40285, maskMove500), (EN.Certificate.SharedKeys.v40878,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 329), mark84, mark329, template251, [
       (EN.Certificate.SharedKeys.v40296, maskMove500), (EN.Certificate.SharedKeys.v40887,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 330), mark84, mark330, template251, [
       (EN.Certificate.SharedKeys.v40311, maskMove500), (EN.Certificate.SharedKeys.v40892,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 331), mark84, mark331, template251, [
       (EN.Certificate.SharedKeys.v40273, maskMove500), (EN.Certificate.SharedKeys.v40868,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 332), mark84, mark332, template251, [
       (EN.Certificate.SharedKeys.v40332, maskMove500), (EN.Certificate.SharedKeys.v40894,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 333), mark84, mark333, template251, [
       (EN.Certificate.SharedKeys.v40333, maskMove500), (EN.Certificate.SharedKeys.v40895,
       maskMove1031)]⟩,
     ⟨(blockIndex 84), (blockIndex 334), mark84, mark334, template251, [
       (EN.Certificate.SharedKeys.v40318, maskMove500), (EN.Certificate.SharedKeys.v40878,
       maskMove1035)]⟩,
     ⟨(blockIndex 84), (blockIndex 337), mark84, mark337, template251, [
       (EN.Certificate.SharedKeys.v40325, maskMove500), (EN.Certificate.SharedKeys.v40887,
       maskMove1035)]⟩,
     ⟨(blockIndex 84), (blockIndex 338), mark84, mark338, template251, [
       (EN.Certificate.SharedKeys.v40329, maskMove500), (EN.Certificate.SharedKeys.v40892,
       maskMove1035)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), mark85, mark85, template230, [
       (EN.Certificate.SharedKeys.v21086, maskMove188), (EN.Certificate.SharedKeys.v31288,
       maskMove713)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), mark85, mark86, template230, [
       (EN.Certificate.SharedKeys.v21087, maskMove189), (EN.Certificate.SharedKeys.v31283,
       maskMove714)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), mark85, mark87, template230, [
       (EN.Certificate.SharedKeys.v21088, maskMove188), (EN.Certificate.SharedKeys.v31289,
       maskMove713)]⟩,
     ⟨(blockIndex 85), (blockIndex 88), mark85, mark88, template230, [
       (EN.Certificate.SharedKeys.v21089, maskMove189), (EN.Certificate.SharedKeys.v31286,
       maskMove715)]⟩,
     ⟨(blockIndex 85), (blockIndex 127), mark85, mark127, template231, [
       (EN.Certificate.SharedKeys.v27275, maskMove219), (EN.Certificate.SharedKeys.v37003,
       maskMove738)]⟩,
     ⟨(blockIndex 85), (blockIndex 129), mark85, mark129, template231, [
       (EN.Certificate.SharedKeys.v27277, maskMove220), (EN.Certificate.SharedKeys.v37003,
       maskMove740)]⟩,
     ⟨(blockIndex 85), (blockIndex 130), mark85, mark130, template231, [
       (EN.Certificate.SharedKeys.v27278, maskMove220), (EN.Certificate.SharedKeys.v37004,
       maskMove738)]⟩,
     ⟨(blockIndex 85), (blockIndex 131), mark85, mark131, template231, [
       (EN.Certificate.SharedKeys.v27279, maskMove220), (EN.Certificate.SharedKeys.v37004,
       maskMove740)]⟩,
     ⟨(blockIndex 85), (blockIndex 147), mark85, mark147, template232, [
       (EN.Certificate.SharedKeys.v27286, maskMove261), (EN.Certificate.SharedKeys.v37006,
       maskMove774)]⟩,
     ⟨(blockIndex 85), (blockIndex 149), mark85, mark149, template232, [
       (EN.Certificate.SharedKeys.v27283, maskMove261), (EN.Certificate.SharedKeys.v37005,
       maskMove773)]⟩,
     ⟨(blockIndex 85), (blockIndex 150), mark85, mark150, template232, [
       (EN.Certificate.SharedKeys.v27287, maskMove262), (EN.Certificate.SharedKeys.v37007,
       maskMove774)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), mark85, mark151, template233, [
       (EN.Certificate.SharedKeys.v31101, maskMove265), (EN.Certificate.SharedKeys.v38071,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 152), mark85, mark152, template233, [
       (EN.Certificate.SharedKeys.v31104, maskMove266), (EN.Certificate.SharedKeys.v38073,
       maskMove780)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), mark85, mark153, template233, [
       (EN.Certificate.SharedKeys.v31112, maskMove265), (EN.Certificate.SharedKeys.v38080,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 154), mark85, mark154, template233, [
       (EN.Certificate.SharedKeys.v31125, maskMove265), (EN.Certificate.SharedKeys.v38087,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 155), mark85, mark155, template233, [
       (EN.Certificate.SharedKeys.v31130, maskMove265), (EN.Certificate.SharedKeys.v38091,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), mark85, mark156, template233, [
       (EN.Certificate.SharedKeys.v31134, maskMove265), (EN.Certificate.SharedKeys.v38098,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), mark85, mark157, template233, [
       (EN.Certificate.SharedKeys.v31135, maskMove265), (EN.Certificate.SharedKeys.v38094,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), mark85, mark158, template233, [
       (EN.Certificate.SharedKeys.v31137, maskMove265), (EN.Certificate.SharedKeys.v38100,
       maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), mark85, mark159, template233, [
       (EN.Certificate.SharedKeys.v31138, maskMove265), (EN.Certificate.SharedKeys.v38096,
       maskMove780)]⟩] (by checked_rfl)

end Representatives7264

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7296


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 160), mark85, mark160, template233, [
      (EN.Certificate.SharedKeys.v31140, maskMove265), (EN.Certificate.SharedKeys.v38102,
      maskMove778)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), mark85, mark161, template234, [
       (EN.Certificate.SharedKeys.v31252, maskMove271), (EN.Certificate.SharedKeys.v38111,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 162), mark85, mark162, template234, [
       (EN.Certificate.SharedKeys.v31254, maskMove273), (EN.Certificate.SharedKeys.v38113,
       maskMove791)]⟩,
     ⟨(blockIndex 85), (blockIndex 163), mark85, mark163, template234, [
       (EN.Certificate.SharedKeys.v31262, maskMove271), (EN.Certificate.SharedKeys.v38118,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), mark85, mark164, template234, [
       (EN.Certificate.SharedKeys.v31274, maskMove271), (EN.Certificate.SharedKeys.v38122,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), mark85, mark165, template234, [
       (EN.Certificate.SharedKeys.v31263, maskMove272), (EN.Certificate.SharedKeys.v38113,
       maskMove793)]⟩,
     ⟨(blockIndex 85), (blockIndex 166), mark85, mark166, template234, [
       (EN.Certificate.SharedKeys.v31278, maskMove271), (EN.Certificate.SharedKeys.v38125,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), mark85, mark167, template234, [
       (EN.Certificate.SharedKeys.v31281, maskMove271), (EN.Certificate.SharedKeys.v38127,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), mark85, mark168, template234, [
       (EN.Certificate.SharedKeys.v31282, maskMove271), (EN.Certificate.SharedKeys.v38125,
       maskMove789)]⟩,
     ⟨(blockIndex 85), (blockIndex 169), mark85, mark169, template234, [
       (EN.Certificate.SharedKeys.v31284, maskMove271), (EN.Certificate.SharedKeys.v38129,
       maskMove787)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), mark85, mark170, template234, [
       (EN.Certificate.SharedKeys.v31285, maskMove271), (EN.Certificate.SharedKeys.v38126,
       maskMove795)]⟩,
     ⟨(blockIndex 85), (blockIndex 171), mark85, mark171, template234, [
       (EN.Certificate.SharedKeys.v31287, maskMove271), (EN.Certificate.SharedKeys.v38129,
       maskMove789)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), mark85, mark172, template235, [
       (EN.Certificate.SharedKeys.v09389, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), mark85, mark173, template236, [
       (EN.Certificate.SharedKeys.v34755, maskMove314), (EN.Certificate.SharedKeys.v38619,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), mark85, mark174, template235, [
       (EN.Certificate.SharedKeys.v09396, maskMove33)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), mark85, mark175, template236, [
       (EN.Certificate.SharedKeys.v34756, maskMove316), (EN.Certificate.SharedKeys.v38621,
       maskMove850)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), mark85, mark176, template235, [
       (EN.Certificate.SharedKeys.v09426, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), mark85, mark177, template236, [
       (EN.Certificate.SharedKeys.v34766, maskMove314), (EN.Certificate.SharedKeys.v38636,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), mark85, mark178, template235, [
       (EN.Certificate.SharedKeys.v09450, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), mark85, mark179, template236, [
       (EN.Certificate.SharedKeys.v34761, maskMove314), (EN.Certificate.SharedKeys.v38642,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), mark85, mark180, template235, [
       (EN.Certificate.SharedKeys.v09462, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), mark85, mark181, template236, [
       (EN.Certificate.SharedKeys.v34770, maskMove314), (EN.Certificate.SharedKeys.v38654,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), mark85, mark182, template235, [
       (EN.Certificate.SharedKeys.v09469, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), mark85, mark183, template236, [
       (EN.Certificate.SharedKeys.v34772, maskMove314), (EN.Certificate.SharedKeys.v38659,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), mark85, mark184, template235, [
       (EN.Certificate.SharedKeys.v09482, maskMove31)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), mark85, mark185, template236, [
       (EN.Certificate.SharedKeys.v34774, maskMove314), (EN.Certificate.SharedKeys.v38660,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), mark85, mark186, template236, [
       (EN.Certificate.SharedKeys.v34776, maskMove314), (EN.Certificate.SharedKeys.v38651,
       maskMove849)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), mark85, mark187, template237, [
       (EN.Certificate.SharedKeys.v34839, maskMove321), (EN.Certificate.SharedKeys.v38680,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), mark85, mark188, template237, [
       (EN.Certificate.SharedKeys.v34840, maskMove325), (EN.Certificate.SharedKeys.v38682,
       maskMove854)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), mark85, mark189, template237, [
       (EN.Certificate.SharedKeys.v34851, maskMove321), (EN.Certificate.SharedKeys.v38697,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 190), mark85, mark190, template237, [
       (EN.Certificate.SharedKeys.v34846, maskMove321), (EN.Certificate.SharedKeys.v38703,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 191), mark85, mark191, template237, [
       (EN.Certificate.SharedKeys.v34846, maskMove322), (EN.Certificate.SharedKeys.v38670,
       maskMove853)]⟩] (by checked_rfl)

end Representatives7296

namespace Representatives7328


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 192), mark85, mark192, template237, [
      (EN.Certificate.SharedKeys.v34855, maskMove321), (EN.Certificate.SharedKeys.v38715,
      maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 193), mark85, mark193, template237, [
       (EN.Certificate.SharedKeys.v34857, maskMove321), (EN.Certificate.SharedKeys.v38720,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 194), mark85, mark194, template237, [
       (EN.Certificate.SharedKeys.v34859, maskMove321), (EN.Certificate.SharedKeys.v38721,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 195), mark85, mark195, template237, [
       (EN.Certificate.SharedKeys.v34861, maskMove321), (EN.Certificate.SharedKeys.v38712,
       maskMove853)]⟩,
     ⟨(blockIndex 85), (blockIndex 196), mark85, mark196, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove330), (EN.Certificate.SharedKeys.v39615,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 197), mark85, mark197, template238, [
       (EN.Certificate.SharedKeys.v35230, maskMove328), (EN.Certificate.SharedKeys.v39627,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 198), mark85, mark198, template238, [
       (EN.Certificate.SharedKeys.v35241, maskMove328), (EN.Certificate.SharedKeys.v39648,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 199), mark85, mark199, template238, [
       (EN.Certificate.SharedKeys.v35236, maskMove328), (EN.Certificate.SharedKeys.v39657,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 200), mark85, mark200, template238, [
       (EN.Certificate.SharedKeys.v35227, maskMove330), (EN.Certificate.SharedKeys.v39683,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 201), mark85, mark201, template238, [
       (EN.Certificate.SharedKeys.v35239, maskMove330), (EN.Certificate.SharedKeys.v39690,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 202), mark85, mark202, template238, [
       (EN.Certificate.SharedKeys.v35234, maskMove330), (EN.Certificate.SharedKeys.v39665,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 203), mark85, mark203, template238, [
       (EN.Certificate.SharedKeys.v35243, maskMove330), (EN.Certificate.SharedKeys.v39692,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 204), mark85, mark204, template238, [
       (EN.Certificate.SharedKeys.v35245, maskMove330), (EN.Certificate.SharedKeys.v39678,
       maskMove856)]⟩,
     ⟨(blockIndex 85), (blockIndex 205), mark85, mark205, template239, [
       (EN.Certificate.SharedKeys.v35401, maskMove333), (EN.Certificate.SharedKeys.v39720,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 206), mark85, mark206, template239, [
       (EN.Certificate.SharedKeys.v35410, maskMove333), (EN.Certificate.SharedKeys.v39732,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 207), mark85, mark207, template239, [
       (EN.Certificate.SharedKeys.v35432, maskMove333), (EN.Certificate.SharedKeys.v39753,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 208), mark85, mark208, template239, [
       (EN.Certificate.SharedKeys.v35425, maskMove333), (EN.Certificate.SharedKeys.v39762,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), mark85, mark209, template239, [
       (EN.Certificate.SharedKeys.v35418, maskMove333), (EN.Certificate.SharedKeys.v39707,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), mark85, mark210, template239, [
       (EN.Certificate.SharedKeys.v35439, maskMove333), (EN.Certificate.SharedKeys.v39788,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), mark85, mark211, template239, [
       (EN.Certificate.SharedKeys.v35446, maskMove333), (EN.Certificate.SharedKeys.v39795,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), mark85, mark212, template239, [
       (EN.Certificate.SharedKeys.v35443, maskMove333), (EN.Certificate.SharedKeys.v39770,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 213), mark85, mark213, template239, [
       (EN.Certificate.SharedKeys.v35448, maskMove333), (EN.Certificate.SharedKeys.v39797,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 214), mark85, mark214, template239, [
       (EN.Certificate.SharedKeys.v35450, maskMove333), (EN.Certificate.SharedKeys.v39783,
       maskMove858)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), mark85, mark215, template240, [
       (EN.Certificate.SharedKeys.v35231, maskMove349), (EN.Certificate.SharedKeys.v39629,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), mark85, mark216, template240, [
       (EN.Certificate.SharedKeys.v35223, maskMove349), (EN.Certificate.SharedKeys.v39617,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 217), mark85, mark217, template240, [
       (EN.Certificate.SharedKeys.v35243, maskMove349), (EN.Certificate.SharedKeys.v39650,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), mark85, mark218, template240, [
       (EN.Certificate.SharedKeys.v35237, maskMove349), (EN.Certificate.SharedKeys.v39659,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), mark85, mark219, template240, [
       (EN.Certificate.SharedKeys.v35231, maskMove351), (EN.Certificate.SharedKeys.v39685,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), mark85, mark220, template240, [
       (EN.Certificate.SharedKeys.v35246, maskMove349), (EN.Certificate.SharedKeys.v39695,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), mark85, mark221, template240, [
       (EN.Certificate.SharedKeys.v35243, maskMove351), (EN.Certificate.SharedKeys.v39692,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), mark85, mark222, template240, [
       (EN.Certificate.SharedKeys.v35237, maskMove351), (EN.Certificate.SharedKeys.v39667,
       maskMove876)]⟩,
     ⟨(blockIndex 85), (blockIndex 223), mark85, mark223, template240, [
       (EN.Certificate.SharedKeys.v35248, maskMove349), (EN.Certificate.SharedKeys.v39680,
       maskMove876)]⟩] (by checked_rfl)

end Representatives7328

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end
