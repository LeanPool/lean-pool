/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock313.B0012.FirstHalf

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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock313.B0015 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3648


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 175), mark29, mark175, template246, [
      (EN.Certificate.SharedKeys.v19397, maskMove478), (EN.Certificate.SharedKeys.v20122,
      maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 177), mark29, mark177, template246, [
       (EN.Certificate.SharedKeys.v19393, maskMove478), (EN.Certificate.SharedKeys.v20118,
       maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), mark29, mark178, template246, [
       (EN.Certificate.SharedKeys.v19384, maskMove478), (EN.Certificate.SharedKeys.v20126,
       maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), mark29, mark179, template246, [
       (EN.Certificate.SharedKeys.v19401, maskMove478), (EN.Certificate.SharedKeys.v20124,
       maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 181), mark29, mark181, template247, [
       (EN.Certificate.SharedKeys.v19998, maskMove489), (EN.Certificate.SharedKeys.v20225,
       maskMove1131)]⟩,
     ⟨(blockIndex 29), (blockIndex 182), mark29, mark182, template247, [
       (EN.Certificate.SharedKeys.v19999, maskMove489), (EN.Certificate.SharedKeys.v20226,
       maskMove1131)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), mark29, mark184, template247, [
       (EN.Certificate.SharedKeys.v20002, maskMove489), (EN.Certificate.SharedKeys.v20227,
       maskMove1131)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), mark29, mark185, template247, [
       (EN.Certificate.SharedKeys.v20000, maskMove489), (EN.Certificate.SharedKeys.v20208,
       maskMove1131)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), mark29, mark186, template247, [
       (EN.Certificate.SharedKeys.v20001, maskMove489), (EN.Certificate.SharedKeys.v20220,
       maskMove1131)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), mark29, mark188, template248, [
       (EN.Certificate.SharedKeys.v20018, maskMove492), (EN.Certificate.SharedKeys.v20264,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 189), mark29, mark189, template248, [
       (EN.Certificate.SharedKeys.v20019, maskMove492), (EN.Certificate.SharedKeys.v20265,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), mark29, mark191, template248, [
       (EN.Certificate.SharedKeys.v20014, maskMove492), (EN.Certificate.SharedKeys.v20240,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), mark29, mark192, template248, [
       (EN.Certificate.SharedKeys.v20022, maskMove492), (EN.Certificate.SharedKeys.v20266,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 193), mark29, mark193, template248, [
       (EN.Certificate.SharedKeys.v20020, maskMove492), (EN.Certificate.SharedKeys.v20247,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), mark29, mark194, template248, [
       (EN.Certificate.SharedKeys.v20021, maskMove492), (EN.Certificate.SharedKeys.v20259,
       maskMove1137)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), mark29, mark196, template249, [
       (EN.Certificate.SharedKeys.v18982, maskMove523), (EN.Certificate.SharedKeys.v20155,
       maskMove1199)]⟩,
     ⟨(blockIndex 29), (blockIndex 197), mark29, mark197, template249, [
       (EN.Certificate.SharedKeys.v18979, maskMove523), (EN.Certificate.SharedKeys.v20156,
       maskMove1199)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), mark29, mark199, template249, [
       (EN.Certificate.SharedKeys.v18971, maskMove523), (EN.Certificate.SharedKeys.v20157,
       maskMove1199)]⟩,
     ⟨(blockIndex 29), (blockIndex 200), mark29, mark200, template249, [
       (EN.Certificate.SharedKeys.v18966, maskMove523), (EN.Certificate.SharedKeys.v20138,
       maskMove1199)]⟩,
     ⟨(blockIndex 29), (blockIndex 201), mark29, mark201, template249, [
       (EN.Certificate.SharedKeys.v18983, maskMove523), (EN.Certificate.SharedKeys.v20150,
       maskMove1199)]⟩,
     ⟨(blockIndex 29), (blockIndex 203), mark29, mark203, template250, [
       (EN.Certificate.SharedKeys.v19462, maskMove528), (EN.Certificate.SharedKeys.v20194,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), mark29, mark204, template250, [
       (EN.Certificate.SharedKeys.v19459, maskMove528), (EN.Certificate.SharedKeys.v20195,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), mark29, mark206, template250, [
       (EN.Certificate.SharedKeys.v19455, maskMove528), (EN.Certificate.SharedKeys.v20170,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 207), mark29, mark207, template250, [
       (EN.Certificate.SharedKeys.v19446, maskMove528), (EN.Certificate.SharedKeys.v20196,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), mark29, mark208, template250, [
       (EN.Certificate.SharedKeys.v19440, maskMove528), (EN.Certificate.SharedKeys.v20177,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), mark29, mark209, template250, [
       (EN.Certificate.SharedKeys.v19463, maskMove528), (EN.Certificate.SharedKeys.v20189,
       maskMove1202)]⟩,
     ⟨(blockIndex 29), (blockIndex 211), mark29, mark211, template251, [
       (EN.Certificate.SharedKeys.v20053, maskMove539), (EN.Certificate.SharedKeys.v20303,
       maskMove1215)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), mark29, mark212, template251, [
       (EN.Certificate.SharedKeys.v20054, maskMove539), (EN.Certificate.SharedKeys.v20304,
       maskMove1215)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), mark29, mark214, template251, [
       (EN.Certificate.SharedKeys.v20055, maskMove539), (EN.Certificate.SharedKeys.v20305,
       maskMove1215)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), mark29, mark215, template251, [
       (EN.Certificate.SharedKeys.v20042, maskMove539), (EN.Certificate.SharedKeys.v20286,
       maskMove1215)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), mark29, mark216, template251, [
       (EN.Certificate.SharedKeys.v20036, maskMove539), (EN.Certificate.SharedKeys.v20279,
       maskMove1215)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), mark29, mark217, template251, [
       (EN.Certificate.SharedKeys.v20048, maskMove539), (EN.Certificate.SharedKeys.v20298,
       maskMove1215)]⟩] (by checked_rfl)

end Representatives3648

namespace Representatives3680


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 219), mark29, mark219, template252, [
      (EN.Certificate.SharedKeys.v20092, maskMove542), (EN.Certificate.SharedKeys.v20351,
      maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 220), mark29, mark220, template252, [
       (EN.Certificate.SharedKeys.v20093, maskMove542), (EN.Certificate.SharedKeys.v20352,
       maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 222), mark29, mark222, template252, [
       (EN.Certificate.SharedKeys.v20068, maskMove542), (EN.Certificate.SharedKeys.v20319,
       maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), mark29, mark223, template252, [
       (EN.Certificate.SharedKeys.v20094, maskMove542), (EN.Certificate.SharedKeys.v20353,
       maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), mark29, mark224, template252, [
       (EN.Certificate.SharedKeys.v20081, maskMove542), (EN.Certificate.SharedKeys.v20334,
       maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), mark29, mark225, template252, [
       (EN.Certificate.SharedKeys.v20075, maskMove542), (EN.Certificate.SharedKeys.v20327,
       maskMove1220)]⟩,
     ⟨(blockIndex 29), (blockIndex 226), mark29, mark226, template252, [
       (EN.Certificate.SharedKeys.v20087, maskMove542), (EN.Certificate.SharedKeys.v20346,
       maskMove1220)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), mark30, mark30, template209, [
       (EN.Certificate.SharedKeys.v00811, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), mark30, mark31, template210, [
       (EN.Certificate.SharedKeys.v03927, maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), mark30, mark32, template209, [
       (EN.Certificate.SharedKeys.v00829, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), mark30, mark33, template210, [
       (EN.Certificate.SharedKeys.v03933, maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 34), mark30, mark34, template209, [
       (EN.Certificate.SharedKeys.v00848, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), mark30, mark35, template210, [
       (EN.Certificate.SharedKeys.v03940, maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), mark30, mark36, template210, [
       (EN.Certificate.SharedKeys.v03947, maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 37), mark30, mark37, template211, [
       (EN.Certificate.SharedKeys.v04084, maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), mark30, mark38, template211, [
       (EN.Certificate.SharedKeys.v04102, maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), mark30, mark39, template211, [
       (EN.Certificate.SharedKeys.v04107, maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 40), mark30, mark40, template211, [
       (EN.Certificate.SharedKeys.v04084, maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 41), mark30, mark41, template211, [
       (EN.Certificate.SharedKeys.v04114, maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 42), mark30, mark42, template211, [
       (EN.Certificate.SharedKeys.v04114, maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 43), mark30, mark43, template212, [
       (EN.Certificate.SharedKeys.v04500, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 44), mark30, mark44, template212, [
       (EN.Certificate.SharedKeys.v04517, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 45), mark30, mark45, template212, [
       (EN.Certificate.SharedKeys.v04522, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 46), mark30, mark46, template212, [
       (EN.Certificate.SharedKeys.v04529, maskMove24)]⟩,
     ⟨(blockIndex 30), (blockIndex 47), mark30, mark47, template212, [
       (EN.Certificate.SharedKeys.v04528, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), mark30, mark48, template212, [
       (EN.Certificate.SharedKeys.v04535, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), mark30, mark49, template213, [
       (EN.Certificate.SharedKeys.v04574, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 50), mark30, mark50, template213, [
       (EN.Certificate.SharedKeys.v04599, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 51), mark30, mark51, template213, [
       (EN.Certificate.SharedKeys.v04604, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 52), mark30, mark52, template213, [
       (EN.Certificate.SharedKeys.v04574, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), mark30, mark53, template213, [
       (EN.Certificate.SharedKeys.v04616, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), mark30, mark54, template213, [
       (EN.Certificate.SharedKeys.v04610, maskMove28)]⟩] (by checked_rfl)

end Representatives3680

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3712


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 55), mark30, mark55, template213, [
      (EN.Certificate.SharedKeys.v04616, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), mark30, mark56, template214, [
       (EN.Certificate.SharedKeys.v00773, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), mark30, mark57, template215, [
       (EN.Certificate.SharedKeys.v04703, maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), mark30, mark58, template214, [
       (EN.Certificate.SharedKeys.v00810, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), mark30, mark59, template215, [
       (EN.Certificate.SharedKeys.v04697, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), mark30, mark60, template214, [
       (EN.Certificate.SharedKeys.v00828, maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), mark30, mark61, template215, [
       (EN.Certificate.SharedKeys.v04709, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), mark30, mark62, template214, [
       (EN.Certificate.SharedKeys.v00847, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), mark30, mark63, template215, [
       (EN.Certificate.SharedKeys.v04723, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), mark30, mark64, template215, [
       (EN.Certificate.SharedKeys.v04716, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), mark30, mark65, template216, [
       (EN.Certificate.SharedKeys.v04759, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), mark30, mark66, template216, [
       (EN.Certificate.SharedKeys.v04784, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), mark30, mark67, template216, [
       (EN.Certificate.SharedKeys.v04797, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 68), mark30, mark68, template216, [
       (EN.Certificate.SharedKeys.v04791, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), mark30, mark69, template216, [
       (EN.Certificate.SharedKeys.v04804, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), mark30, mark70, template216, [
       (EN.Certificate.SharedKeys.v04811, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), mark30, mark71, template217, [
       (EN.Certificate.SharedKeys.v04996, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), mark30, mark72, template217, [
       (EN.Certificate.SharedKeys.v05014, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), mark30, mark73, template217, [
       (EN.Certificate.SharedKeys.v05021, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), mark30, mark74, template217, [
       (EN.Certificate.SharedKeys.v05032, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), mark30, mark75, template217, [
       (EN.Certificate.SharedKeys.v05027, maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), mark30, mark76, template217, [
       (EN.Certificate.SharedKeys.v05039, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), mark30, mark77, template218, [
       (EN.Certificate.SharedKeys.v05229, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 78), mark30, mark78, template218, [
       (EN.Certificate.SharedKeys.v05306, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 79), mark30, mark79, template218, [
       (EN.Certificate.SharedKeys.v05313, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 80), mark30, mark80, template218, [
       (EN.Certificate.SharedKeys.v05271, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 81), mark30, mark81, template218, [
       (EN.Certificate.SharedKeys.v05327, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 82), mark30, mark82, template218, [
       (EN.Certificate.SharedKeys.v05320, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 83), mark30, mark83, template218, [
       (EN.Certificate.SharedKeys.v05334, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 84), mark30, mark84, template219, [
       (EN.Certificate.SharedKeys.v05419, maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 85), mark30, mark85, template219, [
       (EN.Certificate.SharedKeys.v05414, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 86), mark30, mark86, template219, [
       (EN.Certificate.SharedKeys.v05426, maskMove40)]⟩] (by checked_rfl)

end Representatives3712

namespace Representatives3744


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 87), mark30, mark87, template219, [
      (EN.Certificate.SharedKeys.v05440, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 88), mark30, mark88, template219, [
       (EN.Certificate.SharedKeys.v05433, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 89), mark30, mark89, template219, [
       (EN.Certificate.SharedKeys.v05447, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 90), mark30, mark90, template220, [
       (EN.Certificate.SharedKeys.v05550, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 91), mark30, mark91, template220, [
       (EN.Certificate.SharedKeys.v05585, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 92), mark30, mark92, template220, [
       (EN.Certificate.SharedKeys.v05592, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 93), mark30, mark93, template220, [
       (EN.Certificate.SharedKeys.v05508, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 94), mark30, mark94, template220, [
       (EN.Certificate.SharedKeys.v05613, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 95), mark30, mark95, template220, [
       (EN.Certificate.SharedKeys.v05599, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 96), mark30, mark96, template220, [
       (EN.Certificate.SharedKeys.v05606, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 97), mark30, mark97, template221, [
       (EN.Certificate.SharedKeys.v06217, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 98), mark30, mark98, template221, [
       (EN.Certificate.SharedKeys.v06259, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 99), mark30, mark99, template221, [
       (EN.Certificate.SharedKeys.v06266, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 100), mark30, mark100, template221, [
       (EN.Certificate.SharedKeys.v06294, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 101), mark30, mark101, template221, [
       (EN.Certificate.SharedKeys.v06273, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 102), mark30, mark102, template221, [
       (EN.Certificate.SharedKeys.v06280, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 103), mark30, mark103, template221, [
       (EN.Certificate.SharedKeys.v06287, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 104), mark30, mark104, template222, [
       (EN.Certificate.SharedKeys.v06469, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 105), mark30, mark105, template222, [
       (EN.Certificate.SharedKeys.v06511, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 106), mark30, mark106, template222, [
       (EN.Certificate.SharedKeys.v06518, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 107), mark30, mark107, template222, [
       (EN.Certificate.SharedKeys.v06420, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 108), mark30, mark108, template222, [
       (EN.Certificate.SharedKeys.v06546, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 109), mark30, mark109, template222, [
       (EN.Certificate.SharedKeys.v06525, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 110), mark30, mark110, template222, [
       (EN.Certificate.SharedKeys.v06532, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 111), mark30, mark111, template222, [
       (EN.Certificate.SharedKeys.v06539, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 112), mark30, mark112, template253, [
       (EN.Certificate.SharedKeys.v00772, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 113), mark30, mark113, template254, [
       (EN.Certificate.SharedKeys.v04708, maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 114), mark30, mark114, template253, [
       (EN.Certificate.SharedKeys.v00809, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 115), mark30, mark115, template254, [
       (EN.Certificate.SharedKeys.v04729, maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), mark30, mark116, template253, [
       (EN.Certificate.SharedKeys.v00828, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), mark30, mark117, template254, [
       (EN.Certificate.SharedKeys.v04709, maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 118), mark30, mark118, template253, [
       (EN.Certificate.SharedKeys.v00846, maskMove0)]⟩] (by checked_rfl)

end Representatives3744

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3776


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 119), mark30, mark119, template254, [
      (EN.Certificate.SharedKeys.v04734, maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 120), mark30, mark120, template254, [
       (EN.Certificate.SharedKeys.v04735, maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), mark30, mark121, template255, [
       (EN.Certificate.SharedKeys.v04766, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), mark30, mark122, template255, [
       (EN.Certificate.SharedKeys.v04818, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 123), mark30, mark123, template255, [
       (EN.Certificate.SharedKeys.v04797, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), mark30, mark124, template255, [
       (EN.Certificate.SharedKeys.v04797, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), mark30, mark125, template255, [
       (EN.Certificate.SharedKeys.v04824, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 126), mark30, mark126, template255, [
       (EN.Certificate.SharedKeys.v04830, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), mark30, mark127, template256, [
       (EN.Certificate.SharedKeys.v05003, maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), mark30, mark128, template256, [
       (EN.Certificate.SharedKeys.v05046, maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 129), mark30, mark129, template256, [
       (EN.Certificate.SharedKeys.v05021, maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), mark30, mark130, template256, [
       (EN.Certificate.SharedKeys.v05052, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), mark30, mark131, template256, [
       (EN.Certificate.SharedKeys.v05031, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 132), mark30, mark132, template256, [
       (EN.Certificate.SharedKeys.v05057, maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), mark30, mark133, template257, [
       (EN.Certificate.SharedKeys.v05236, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), mark30, mark134, template257, [
       (EN.Certificate.SharedKeys.v05341, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 135), mark30, mark135, template257, [
       (EN.Certificate.SharedKeys.v05313, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), mark30, mark136, template257, [
       (EN.Certificate.SharedKeys.v05278, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 137), mark30, mark137, template257, [
       (EN.Certificate.SharedKeys.v05355, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 138), mark30, mark138, template257, [
       (EN.Certificate.SharedKeys.v05348, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 139), mark30, mark139, template257, [
       (EN.Certificate.SharedKeys.v05362, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 140), mark30, mark140, template258, [
       (EN.Certificate.SharedKeys.v05425, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 141), mark30, mark141, template258, [
       (EN.Certificate.SharedKeys.v05452, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 142), mark30, mark142, template258, [
       (EN.Certificate.SharedKeys.v05426, maskMove52)]⟩,
     ⟨(blockIndex 30), (blockIndex 143), mark30, mark143, template258, [
       (EN.Certificate.SharedKeys.v05464, maskMove52)]⟩,
     ⟨(blockIndex 30), (blockIndex 144), mark30, mark144, template258, [
       (EN.Certificate.SharedKeys.v05457, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 145), mark30, mark145, template258, [
       (EN.Certificate.SharedKeys.v05463, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 146), mark30, mark146, template259, [
       (EN.Certificate.SharedKeys.v05557, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 147), mark30, mark147, template259, [
       (EN.Certificate.SharedKeys.v05620, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 148), mark30, mark148, template259, [
       (EN.Certificate.SharedKeys.v05592, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 149), mark30, mark149, template259, [
       (EN.Certificate.SharedKeys.v05515, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 150), mark30, mark150, template259, [
       (EN.Certificate.SharedKeys.v05641, maskMove53)]⟩] (by checked_rfl)

end Representatives3776

namespace Representatives3808


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 151), mark30, mark151, template259, [
      (EN.Certificate.SharedKeys.v05627, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 152), mark30, mark152, template259, [
       (EN.Certificate.SharedKeys.v05634, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 153), mark30, mark153, template260, [
       (EN.Certificate.SharedKeys.v06224, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 154), mark30, mark154, template260, [
       (EN.Certificate.SharedKeys.v06301, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 155), mark30, mark155, template260, [
       (EN.Certificate.SharedKeys.v06266, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 156), mark30, mark156, template260, [
       (EN.Certificate.SharedKeys.v06329, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 157), mark30, mark157, template260, [
       (EN.Certificate.SharedKeys.v06308, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 158), mark30, mark158, template260, [
       (EN.Certificate.SharedKeys.v06315, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 159), mark30, mark159, template260, [
       (EN.Certificate.SharedKeys.v06322, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 160), mark30, mark160, template261, [
       (EN.Certificate.SharedKeys.v06476, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 161), mark30, mark161, template261, [
       (EN.Certificate.SharedKeys.v06553, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 162), mark30, mark162, template261, [
       (EN.Certificate.SharedKeys.v06518, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 163), mark30, mark163, template261, [
       (EN.Certificate.SharedKeys.v06427, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 164), mark30, mark164, template261, [
       (EN.Certificate.SharedKeys.v06581, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 165), mark30, mark165, template261, [
       (EN.Certificate.SharedKeys.v06560, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 166), mark30, mark166, template261, [
       (EN.Certificate.SharedKeys.v06567, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 167), mark30, mark167, template261, [
       (EN.Certificate.SharedKeys.v06574, maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 168), mark30, mark168, template223, [
       (EN.Certificate.SharedKeys.v07020, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 169), mark30, mark169, template223, [
       (EN.Certificate.SharedKeys.v07040, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 170), mark30, mark170, template223, [
       (EN.Certificate.SharedKeys.v07046, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 171), mark30, mark171, template223, [
       (EN.Certificate.SharedKeys.v07067, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 172), mark30, mark172, template223, [
       (EN.Certificate.SharedKeys.v07053, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 173), mark30, mark173, template223, [
       (EN.Certificate.SharedKeys.v07060, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 174), mark30, mark174, template224, [
       (EN.Certificate.SharedKeys.v07138, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 175), mark30, mark175, template224, [
       (EN.Certificate.SharedKeys.v07158, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 176), mark30, mark176, template224, [
       (EN.Certificate.SharedKeys.v07164, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 177), mark30, mark177, template224, [
       (EN.Certificate.SharedKeys.v07112, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 178), mark30, mark178, template224, [
       (EN.Certificate.SharedKeys.v07185, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 179), mark30, mark179, template224, [
       (EN.Certificate.SharedKeys.v07171, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 180), mark30, mark180, template224, [
       (EN.Certificate.SharedKeys.v07178, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 181), mark30, mark181, template225, [
       (EN.Certificate.SharedKeys.v07416, maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 182), mark30, mark182, template225, [
       (EN.Certificate.SharedKeys.v07441, maskMove60)]⟩] (by checked_rfl)

end Representatives3808

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3840


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 183), mark30, mark183, template225, [
      (EN.Certificate.SharedKeys.v07447, maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 184), mark30, mark184, template225, [
       (EN.Certificate.SharedKeys.v07465, maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 185), mark30, mark185, template225, [
       (EN.Certificate.SharedKeys.v07428, maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 186), mark30, mark186, template225, [
       (EN.Certificate.SharedKeys.v07454, maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 187), mark30, mark187, template225, [
       (EN.Certificate.SharedKeys.v07459, maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 188), mark30, mark188, template226, [
       (EN.Certificate.SharedKeys.v07506, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 189), mark30, mark189, template226, [
       (EN.Certificate.SharedKeys.v07531, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 190), mark30, mark190, template226, [
       (EN.Certificate.SharedKeys.v07537, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 191), mark30, mark191, template226, [
       (EN.Certificate.SharedKeys.v07488, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 192), mark30, mark192, template226, [
       (EN.Certificate.SharedKeys.v07555, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 193), mark30, mark193, template226, [
       (EN.Certificate.SharedKeys.v07518, maskMove66)]⟩,
     ⟨(blockIndex 30), (blockIndex 194), mark30, mark194, template226, [
       (EN.Certificate.SharedKeys.v07544, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 195), mark30, mark195, template226, [
       (EN.Certificate.SharedKeys.v07549, maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 196), mark30, mark196, template227, [
       (EN.Certificate.SharedKeys.v07574, maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 197), mark30, mark197, template227, [
       (EN.Certificate.SharedKeys.v07598, maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 198), mark30, mark198, template227, [
       (EN.Certificate.SharedKeys.v07604, maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 199), mark30, mark199, template227, [
       (EN.Certificate.SharedKeys.v07620, maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 200), mark30, mark200, template227, [
       (EN.Certificate.SharedKeys.v07584, maskMove70)]⟩,
     ⟨(blockIndex 30), (blockIndex 201), mark30, mark201, template227, [
       (EN.Certificate.SharedKeys.v07610, maskMove70)]⟩,
     ⟨(blockIndex 30), (blockIndex 202), mark30, mark202, template227, [
       (EN.Certificate.SharedKeys.v07614, maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 203), mark30, mark203, template228, [
       (EN.Certificate.SharedKeys.v07658, maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 204), mark30, mark204, template228, [
       (EN.Certificate.SharedKeys.v07682, maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 205), mark30, mark205, template228, [
       (EN.Certificate.SharedKeys.v07688, maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 206), mark30, mark206, template228, [
       (EN.Certificate.SharedKeys.v07641, maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 207), mark30, mark207, template228, [
       (EN.Certificate.SharedKeys.v07704, maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 208), mark30, mark208, template228, [
       (EN.Certificate.SharedKeys.v07668, maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 209), mark30, mark209, template228, [
       (EN.Certificate.SharedKeys.v07694, maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 210), mark30, mark210, template228, [
       (EN.Certificate.SharedKeys.v07698, maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 211), mark30, mark211, template229, [
       (EN.Certificate.SharedKeys.v07831, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 212), mark30, mark212, template229, [
       (EN.Certificate.SharedKeys.v07844, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 213), mark30, mark213, template229, [
       (EN.Certificate.SharedKeys.v07850, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 214), mark30, mark214, template229, [
       (EN.Certificate.SharedKeys.v07857, maskMove76)]⟩] (by checked_rfl)

end Representatives3840

namespace Representatives3872


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 215), mark30, mark215, template229, [
      (EN.Certificate.SharedKeys.v07739, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 216), mark30, mark216, template229, [
       (EN.Certificate.SharedKeys.v07771, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 217), mark30, mark217, template229, [
       (EN.Certificate.SharedKeys.v07804, maskMove76)]⟩,
     ⟨(blockIndex 30), (blockIndex 218), mark30, mark218, template229, [
       (EN.Certificate.SharedKeys.v07811, maskMove77)]⟩,
     ⟨(blockIndex 30), (blockIndex 219), mark30, mark219, template230, [
       (EN.Certificate.SharedKeys.v08031, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 220), mark30, mark220, template230, [
       (EN.Certificate.SharedKeys.v08044, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 221), mark30, mark221, template230, [
       (EN.Certificate.SharedKeys.v08050, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 222), mark30, mark222, template230, [
       (EN.Certificate.SharedKeys.v07901, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 223), mark30, mark223, template230, [
       (EN.Certificate.SharedKeys.v08057, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 224), mark30, mark224, template230, [
       (EN.Certificate.SharedKeys.v07939, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 225), mark30, mark225, template230, [
       (EN.Certificate.SharedKeys.v07971, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 226), mark30, mark226, template230, [
       (EN.Certificate.SharedKeys.v08004, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 227), mark30, mark227, template230, [
       (EN.Certificate.SharedKeys.v08011, maskMove79)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template231, [
       (EN.Certificate.SharedKeys.v16019, maskMove131), (EN.Certificate.SharedKeys.v16515,
       maskMove791)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template231, [
       (EN.Certificate.SharedKeys.v16020, maskMove131), (EN.Certificate.SharedKeys.v16516,
       maskMove791)]⟩,
     ⟨(blockIndex 31), (blockIndex 34), mark31, mark34, template232, [
       (EN.Certificate.SharedKeys.v03940, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), mark31, mark35, template231, [
       (EN.Certificate.SharedKeys.v16018, maskMove133), (EN.Certificate.SharedKeys.v16518,
       maskMove791)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), mark31, mark36, template231, [
       (EN.Certificate.SharedKeys.v16021, maskMove132), (EN.Certificate.SharedKeys.v16517,
       maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), mark31, mark37, template233, [
       (EN.Certificate.SharedKeys.v16034, maskMove135), (EN.Certificate.SharedKeys.v16558,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), mark31, mark38, template233, [
       (EN.Certificate.SharedKeys.v16038, maskMove135), (EN.Certificate.SharedKeys.v16563,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), mark31, mark39, template233, [
       (EN.Certificate.SharedKeys.v16039, maskMove135), (EN.Certificate.SharedKeys.v16564,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 40), mark31, mark40, template233, [
       (EN.Certificate.SharedKeys.v16034, maskMove136), (EN.Certificate.SharedKeys.v16552,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 41), mark31, mark41, template233, [
       (EN.Certificate.SharedKeys.v16040, maskMove135), (EN.Certificate.SharedKeys.v16567,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 42), mark31, mark42, template233, [
       (EN.Certificate.SharedKeys.v16040, maskMove136), (EN.Certificate.SharedKeys.v16565,
       maskMove793)]⟩,
     ⟨(blockIndex 31), (blockIndex 43), mark31, mark43, template234, [
       (EN.Certificate.SharedKeys.v16416, maskMove143), (EN.Certificate.SharedKeys.v17768,
       maskMove796)]⟩,
     ⟨(blockIndex 31), (blockIndex 44), mark31, mark44, template234, [
       (EN.Certificate.SharedKeys.v16421, maskMove143), (EN.Certificate.SharedKeys.v17772,
       maskMove796)]⟩,
     ⟨(blockIndex 31), (blockIndex 45), mark31, mark45, template234, [
       (EN.Certificate.SharedKeys.v16422, maskMove143), (EN.Certificate.SharedKeys.v17773,
       maskMove796)]⟩,
     ⟨(blockIndex 31), (blockIndex 46), mark31, mark46, template234, [
       (EN.Certificate.SharedKeys.v16423, maskMove143), (EN.Certificate.SharedKeys.v17775,
       maskMove796)]⟩,
     ⟨(blockIndex 31), (blockIndex 47), mark31, mark47, template234, [
       (EN.Certificate.SharedKeys.v16426, maskMove143), (EN.Certificate.SharedKeys.v17775,
       maskMove797)]⟩,
     ⟨(blockIndex 31), (blockIndex 48), mark31, mark48, template234, [
       (EN.Certificate.SharedKeys.v16424, maskMove143), (EN.Certificate.SharedKeys.v17774,
       maskMove796)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), mark31, mark49, template235, [
       (EN.Certificate.SharedKeys.v16468, maskMove145), (EN.Certificate.SharedKeys.v17795,
       maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), mark31, mark50, template235, [
       (EN.Certificate.SharedKeys.v16473, maskMove145), (EN.Certificate.SharedKeys.v17801,
       maskMove802)]⟩] (by checked_rfl)

end Representatives3872

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3904


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 51), mark31, mark51, template235, [
      (EN.Certificate.SharedKeys.v16474, maskMove145), (EN.Certificate.SharedKeys.v17802,
      maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), mark31, mark52, template235, [
       (EN.Certificate.SharedKeys.v16468, maskMove146), (EN.Certificate.SharedKeys.v17788,
       maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), mark31, mark53, template235, [
       (EN.Certificate.SharedKeys.v16475, maskMove145), (EN.Certificate.SharedKeys.v17806,
       maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), mark31, mark54, template235, [
       (EN.Certificate.SharedKeys.v16477, maskMove145), (EN.Certificate.SharedKeys.v17804,
       maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template235, [
       (EN.Certificate.SharedKeys.v16475, maskMove146), (EN.Certificate.SharedKeys.v17803,
       maskMove802)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template236, [
       (EN.Certificate.SharedKeys.v03905, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template237, [
       (EN.Certificate.SharedKeys.v16674, maskMove182), (EN.Certificate.SharedKeys.v18201,
       maskMove839)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), mark31, mark58, template236, [
       (EN.Certificate.SharedKeys.v03924, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template237, [
       (EN.Certificate.SharedKeys.v16673, maskMove182), (EN.Certificate.SharedKeys.v18200,
       maskMove839)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template236, [
       (EN.Certificate.SharedKeys.v03930, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template237, [
       (EN.Certificate.SharedKeys.v16675, maskMove182), (EN.Certificate.SharedKeys.v18202,
       maskMove839)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template236, [
       (EN.Certificate.SharedKeys.v03937, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template237, [
       (EN.Certificate.SharedKeys.v16676, maskMove182), (EN.Certificate.SharedKeys.v18204,
       maskMove839)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template237, [
       (EN.Certificate.SharedKeys.v16678, maskMove182), (EN.Certificate.SharedKeys.v18206,
       maskMove839)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template238, [
       (EN.Certificate.SharedKeys.v16724, maskMove185), (EN.Certificate.SharedKeys.v18225,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template238, [
       (EN.Certificate.SharedKeys.v16722, maskMove185), (EN.Certificate.SharedKeys.v18231,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template238, [
       (EN.Certificate.SharedKeys.v16725, maskMove185), (EN.Certificate.SharedKeys.v18232,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template238, [
       (EN.Certificate.SharedKeys.v16723, maskMove185), (EN.Certificate.SharedKeys.v18218,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template238, [
       (EN.Certificate.SharedKeys.v16726, maskMove185), (EN.Certificate.SharedKeys.v18236,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template238, [
       (EN.Certificate.SharedKeys.v16728, maskMove185), (EN.Certificate.SharedKeys.v18234,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template239, [
       (EN.Certificate.SharedKeys.v18056, maskMove203), (EN.Certificate.SharedKeys.v19018,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template239, [
       (EN.Certificate.SharedKeys.v18062, maskMove203), (EN.Certificate.SharedKeys.v19025,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template239, [
       (EN.Certificate.SharedKeys.v18063, maskMove203), (EN.Certificate.SharedKeys.v19026,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template239, [
       (EN.Certificate.SharedKeys.v18064, maskMove203), (EN.Certificate.SharedKeys.v19030,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template239, [
       (EN.Certificate.SharedKeys.v18066, maskMove203), (EN.Certificate.SharedKeys.v19027,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template239, [
       (EN.Certificate.SharedKeys.v18067, maskMove203), (EN.Certificate.SharedKeys.v19029,
       maskMove848)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template240, [
       (EN.Certificate.SharedKeys.v18128, maskMove206), (EN.Certificate.SharedKeys.v19063,
       maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), mark31, mark78, template240, [
       (EN.Certificate.SharedKeys.v18134, maskMove206), (EN.Certificate.SharedKeys.v19070,
       maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), mark31, mark79, template240, [
       (EN.Certificate.SharedKeys.v18135, maskMove206), (EN.Certificate.SharedKeys.v19071,
       maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), mark31, mark80, template240, [
       (EN.Certificate.SharedKeys.v18121, maskMove206), (EN.Certificate.SharedKeys.v19055,
       maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), mark31, mark81, template240, [
       (EN.Certificate.SharedKeys.v18136, maskMove206), (EN.Certificate.SharedKeys.v19075,
       maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), mark31, mark82, template240, [
       (EN.Certificate.SharedKeys.v18138, maskMove206), (EN.Certificate.SharedKeys.v19072,
       maskMove851)]⟩] (by checked_rfl)

end Representatives3904

namespace Representatives3936


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 83), mark31, mark83, template240, [
      (EN.Certificate.SharedKeys.v18139, maskMove206), (EN.Certificate.SharedKeys.v19074,
      maskMove851)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), mark31, mark84, template241, [
       (EN.Certificate.SharedKeys.v16897, maskMove236), (EN.Certificate.SharedKeys.v18613,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), mark31, mark85, template241, [
       (EN.Certificate.SharedKeys.v16896, maskMove236), (EN.Certificate.SharedKeys.v18612,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), mark31, mark86, template241, [
       (EN.Certificate.SharedKeys.v16898, maskMove236), (EN.Certificate.SharedKeys.v18614,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 87), mark31, mark87, template241, [
       (EN.Certificate.SharedKeys.v16900, maskMove236), (EN.Certificate.SharedKeys.v18617,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), mark31, mark88, template241, [
       (EN.Certificate.SharedKeys.v16899, maskMove236), (EN.Certificate.SharedKeys.v18615,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 89), mark31, mark89, template241, [
       (EN.Certificate.SharedKeys.v16902, maskMove236), (EN.Certificate.SharedKeys.v18619,
       maskMove881)]⟩,
     ⟨(blockIndex 31), (blockIndex 90), mark31, mark90, template242, [
       (EN.Certificate.SharedKeys.v16942, maskMove240), (EN.Certificate.SharedKeys.v18643,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 91), mark31, mark91, template242, [
       (EN.Certificate.SharedKeys.v16941, maskMove240), (EN.Certificate.SharedKeys.v18650,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 92), mark31, mark92, template242, [
       (EN.Certificate.SharedKeys.v16943, maskMove240), (EN.Certificate.SharedKeys.v18651,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 93), mark31, mark93, template242, [
       (EN.Certificate.SharedKeys.v16934, maskMove240), (EN.Certificate.SharedKeys.v18635,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 94), mark31, mark94, template242, [
       (EN.Certificate.SharedKeys.v16945, maskMove240), (EN.Certificate.SharedKeys.v18656,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 95), mark31, mark95, template242, [
       (EN.Certificate.SharedKeys.v16944, maskMove240), (EN.Certificate.SharedKeys.v18652,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 96), mark31, mark96, template242, [
       (EN.Certificate.SharedKeys.v16947, maskMove240), (EN.Certificate.SharedKeys.v18654,
       maskMove884)]⟩,
     ⟨(blockIndex 31), (blockIndex 97), mark31, mark97, template243, [
       (EN.Certificate.SharedKeys.v18432, maskMove249), (EN.Certificate.SharedKeys.v19506,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 98), mark31, mark98, template243, [
       (EN.Certificate.SharedKeys.v18439, maskMove249), (EN.Certificate.SharedKeys.v19514,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 99), mark31, mark99, template243, [
       (EN.Certificate.SharedKeys.v18440, maskMove249), (EN.Certificate.SharedKeys.v19515,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 100), mark31, mark100, template243, [
       (EN.Certificate.SharedKeys.v18442, maskMove249), (EN.Certificate.SharedKeys.v19520,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 101), mark31, mark101, template243, [
       (EN.Certificate.SharedKeys.v18444, maskMove249), (EN.Certificate.SharedKeys.v19517,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 102), mark31, mark102, template243, [
       (EN.Certificate.SharedKeys.v18441, maskMove249), (EN.Certificate.SharedKeys.v19516,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 103), mark31, mark103, template243, [
       (EN.Certificate.SharedKeys.v18445, maskMove249), (EN.Certificate.SharedKeys.v19519,
       maskMove892)]⟩,
     ⟨(blockIndex 31), (blockIndex 104), mark31, mark104, template244, [
       (EN.Certificate.SharedKeys.v18522, maskMove252), (EN.Certificate.SharedKeys.v19561,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 105), mark31, mark105, template244, [
       (EN.Certificate.SharedKeys.v18529, maskMove252), (EN.Certificate.SharedKeys.v19569,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 106), mark31, mark106, template244, [
       (EN.Certificate.SharedKeys.v18530, maskMove252), (EN.Certificate.SharedKeys.v19570,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 107), mark31, mark107, template244, [
       (EN.Certificate.SharedKeys.v18514, maskMove252), (EN.Certificate.SharedKeys.v19552,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 108), mark31, mark108, template244, [
       (EN.Certificate.SharedKeys.v18532, maskMove252), (EN.Certificate.SharedKeys.v19575,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 109), mark31, mark109, template244, [
       (EN.Certificate.SharedKeys.v18534, maskMove252), (EN.Certificate.SharedKeys.v19572,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 110), mark31, mark110, template244, [
       (EN.Certificate.SharedKeys.v18531, maskMove252), (EN.Certificate.SharedKeys.v19571,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 111), mark31, mark111, template244, [
       (EN.Certificate.SharedKeys.v18535, maskMove252), (EN.Certificate.SharedKeys.v19574,
       maskMove895)]⟩,
     ⟨(blockIndex 31), (blockIndex 112), mark31, mark112, template262, [
       (EN.Certificate.SharedKeys.v03904, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 113), mark31, mark113, template263, [
       (EN.Certificate.SharedKeys.v16680, maskMove329), (EN.Certificate.SharedKeys.v18202,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 114), mark31, mark114, template262, [
       (EN.Certificate.SharedKeys.v03923, maskMove18)]⟩] (by checked_rfl)

end Representatives3936

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3968


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 115), mark31, mark115, template263, [
      (EN.Certificate.SharedKeys.v16684, maskMove329), (EN.Certificate.SharedKeys.v18207,
      maskMove980)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), mark31, mark116, template262, [
       (EN.Certificate.SharedKeys.v03930, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), mark31, mark117, template263, [
       (EN.Certificate.SharedKeys.v16675, maskMove329), (EN.Certificate.SharedKeys.v18202,
       maskMove980)]⟩,
     ⟨(blockIndex 31), (blockIndex 118), mark31, mark118, template262, [
       (EN.Certificate.SharedKeys.v03936, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), mark31, mark119, template263, [
       (EN.Certificate.SharedKeys.v16685, maskMove329), (EN.Certificate.SharedKeys.v18209,
       maskMove980)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), mark31, mark120, template263, [
       (EN.Certificate.SharedKeys.v16687, maskMove329), (EN.Certificate.SharedKeys.v18209,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), mark31, mark121, template264, [
       (EN.Certificate.SharedKeys.v16730, maskMove331), (EN.Certificate.SharedKeys.v18226,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), mark31, mark122, template264, [
       (EN.Certificate.SharedKeys.v16734, maskMove331), (EN.Certificate.SharedKeys.v18237,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 123), mark31, mark123, template264, [
       (EN.Certificate.SharedKeys.v16725, maskMove331), (EN.Certificate.SharedKeys.v18232,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), mark31, mark124, template264, [
       (EN.Certificate.SharedKeys.v16725, maskMove332), (EN.Certificate.SharedKeys.v18219,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), mark31, mark125, template264, [
       (EN.Certificate.SharedKeys.v16735, maskMove331), (EN.Certificate.SharedKeys.v18241,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 126), mark31, mark126, template264, [
       (EN.Certificate.SharedKeys.v16737, maskMove331), (EN.Certificate.SharedKeys.v18239,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), mark31, mark127, template265, [
       (EN.Certificate.SharedKeys.v18057, maskMove341), (EN.Certificate.SharedKeys.v19019,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), mark31, mark128, template265, [
       (EN.Certificate.SharedKeys.v18068, maskMove341), (EN.Certificate.SharedKeys.v19032,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), mark31, mark129, template265, [
       (EN.Certificate.SharedKeys.v18063, maskMove341), (EN.Certificate.SharedKeys.v19026,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), mark31, mark130, template265, [
       (EN.Certificate.SharedKeys.v18069, maskMove341), (EN.Certificate.SharedKeys.v19036,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), mark31, mark131, template265, [
       (EN.Certificate.SharedKeys.v18071, maskMove341), (EN.Certificate.SharedKeys.v19033,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 132), mark31, mark132, template265, [
       (EN.Certificate.SharedKeys.v18072, maskMove341), (EN.Certificate.SharedKeys.v19035,
       maskMove989)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), mark31, mark133, template266, [
       (EN.Certificate.SharedKeys.v18129, maskMove344), (EN.Certificate.SharedKeys.v19064,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), mark31, mark134, template266, [
       (EN.Certificate.SharedKeys.v18140, maskMove344), (EN.Certificate.SharedKeys.v19077,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 135), mark31, mark135, template266, [
       (EN.Certificate.SharedKeys.v18135, maskMove344), (EN.Certificate.SharedKeys.v19071,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), mark31, mark136, template266, [
       (EN.Certificate.SharedKeys.v18122, maskMove344), (EN.Certificate.SharedKeys.v19056,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 137), mark31, mark137, template266, [
       (EN.Certificate.SharedKeys.v18141, maskMove344), (EN.Certificate.SharedKeys.v19081,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 138), mark31, mark138, template266, [
       (EN.Certificate.SharedKeys.v18143, maskMove344), (EN.Certificate.SharedKeys.v19078,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), mark31, mark139, template266, [
       (EN.Certificate.SharedKeys.v18144, maskMove344), (EN.Certificate.SharedKeys.v19080,
       maskMove991)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), mark31, mark140, template267, [
       (EN.Certificate.SharedKeys.v16904, maskMove367), (EN.Certificate.SharedKeys.v18614,
       maskMove1009)]⟩,
     ⟨(blockIndex 31), (blockIndex 141), mark31, mark141, template267, [
       (EN.Certificate.SharedKeys.v16908, maskMove367), (EN.Certificate.SharedKeys.v18620,
       maskMove1010)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), mark31, mark142, template267, [
       (EN.Certificate.SharedKeys.v16898, maskMove367), (EN.Certificate.SharedKeys.v18614,
       maskMove1010)]⟩,
     ⟨(blockIndex 31), (blockIndex 143), mark31, mark143, template267, [
       (EN.Certificate.SharedKeys.v16906, maskMove368), (EN.Certificate.SharedKeys.v18623,
       maskMove1010)]⟩,
     ⟨(blockIndex 31), (blockIndex 144), mark31, mark144, template267, [
       (EN.Certificate.SharedKeys.v16901, maskMove368), (EN.Certificate.SharedKeys.v18621,
       maskMove1010)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), mark31, mark145, template267, [
       (EN.Certificate.SharedKeys.v16910, maskMove367), (EN.Certificate.SharedKeys.v18623,
       maskMove1009)]⟩,
     ⟨(blockIndex 31), (blockIndex 146), mark31, mark146, template268, [
       (EN.Certificate.SharedKeys.v16949, maskMove370), (EN.Certificate.SharedKeys.v18644,
       maskMove1013)]⟩] (by checked_rfl)

end Representatives3968

namespace Representatives4000


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 147), mark31, mark147, template268, [
      (EN.Certificate.SharedKeys.v16954, maskMove370), (EN.Certificate.SharedKeys.v18657,
      maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 148), mark31, mark148, template268, [
       (EN.Certificate.SharedKeys.v16943, maskMove370), (EN.Certificate.SharedKeys.v18651,
       maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), mark31, mark149, template268, [
       (EN.Certificate.SharedKeys.v16936, maskMove370), (EN.Certificate.SharedKeys.v18636,
       maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), mark31, mark150, template268, [
       (EN.Certificate.SharedKeys.v16956, maskMove370), (EN.Certificate.SharedKeys.v18662,
       maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 151), mark31, mark151, template268, [
       (EN.Certificate.SharedKeys.v16955, maskMove370), (EN.Certificate.SharedKeys.v18658,
       maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 152), mark31, mark152, template268, [
       (EN.Certificate.SharedKeys.v16958, maskMove370), (EN.Certificate.SharedKeys.v18660,
       maskMove1013)]⟩,
     ⟨(blockIndex 31), (blockIndex 153), mark31, mark153, template269, [
       (EN.Certificate.SharedKeys.v18433, maskMove376), (EN.Certificate.SharedKeys.v19507,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 154), mark31, mark154, template269, [
       (EN.Certificate.SharedKeys.v18446, maskMove376), (EN.Certificate.SharedKeys.v19522,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 155), mark31, mark155, template269, [
       (EN.Certificate.SharedKeys.v18440, maskMove376), (EN.Certificate.SharedKeys.v19515,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 156), mark31, mark156, template269, [
       (EN.Certificate.SharedKeys.v18448, maskMove376), (EN.Certificate.SharedKeys.v19527,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 157), mark31, mark157, template269, [
       (EN.Certificate.SharedKeys.v18450, maskMove376), (EN.Certificate.SharedKeys.v19524,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 158), mark31, mark158, template269, [
       (EN.Certificate.SharedKeys.v18447, maskMove376), (EN.Certificate.SharedKeys.v19523,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 159), mark31, mark159, template269, [
       (EN.Certificate.SharedKeys.v18451, maskMove376), (EN.Certificate.SharedKeys.v19526,
       maskMove1019)]⟩,
     ⟨(blockIndex 31), (blockIndex 160), mark31, mark160, template270, [
       (EN.Certificate.SharedKeys.v18523, maskMove379), (EN.Certificate.SharedKeys.v19562,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 161), mark31, mark161, template270, [
       (EN.Certificate.SharedKeys.v18536, maskMove379), (EN.Certificate.SharedKeys.v19577,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 162), mark31, mark162, template270, [
       (EN.Certificate.SharedKeys.v18530, maskMove379), (EN.Certificate.SharedKeys.v19570,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 163), mark31, mark163, template270, [
       (EN.Certificate.SharedKeys.v18515, maskMove379), (EN.Certificate.SharedKeys.v19553,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 164), mark31, mark164, template270, [
       (EN.Certificate.SharedKeys.v18538, maskMove379), (EN.Certificate.SharedKeys.v19582,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 165), mark31, mark165, template270, [
       (EN.Certificate.SharedKeys.v18540, maskMove379), (EN.Certificate.SharedKeys.v19579,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 166), mark31, mark166, template270, [
       (EN.Certificate.SharedKeys.v18537, maskMove379), (EN.Certificate.SharedKeys.v19578,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 167), mark31, mark167, template270, [
       (EN.Certificate.SharedKeys.v18541, maskMove379), (EN.Certificate.SharedKeys.v19581,
       maskMove1021)]⟩,
     ⟨(blockIndex 31), (blockIndex 168), mark31, mark168, template245, [
       (EN.Certificate.SharedKeys.v18931, maskMove473), (EN.Certificate.SharedKeys.v20104,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 169), mark31, mark169, template245, [
       (EN.Certificate.SharedKeys.v18929, maskMove473), (EN.Certificate.SharedKeys.v20109,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 170), mark31, mark170, template245, [
       (EN.Certificate.SharedKeys.v18930, maskMove473), (EN.Certificate.SharedKeys.v20110,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 171), mark31, mark171, template245, [
       (EN.Certificate.SharedKeys.v18922, maskMove473), (EN.Certificate.SharedKeys.v20114,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 172), mark31, mark172, template245, [
       (EN.Certificate.SharedKeys.v18932, maskMove473), (EN.Certificate.SharedKeys.v20111,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 173), mark31, mark173, template245, [
       (EN.Certificate.SharedKeys.v18933, maskMove473), (EN.Certificate.SharedKeys.v20112,
       maskMove1119)]⟩,
     ⟨(blockIndex 31), (blockIndex 174), mark31, mark174, template246, [
       (EN.Certificate.SharedKeys.v19397, maskMove478), (EN.Certificate.SharedKeys.v20122,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 175), mark31, mark175, template246, [
       (EN.Certificate.SharedKeys.v19395, maskMove478), (EN.Certificate.SharedKeys.v20127,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 176), mark31, mark176, template246, [
       (EN.Certificate.SharedKeys.v19396, maskMove478), (EN.Certificate.SharedKeys.v20128,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 177), mark31, mark177, template246, [
       (EN.Certificate.SharedKeys.v19392, maskMove478), (EN.Certificate.SharedKeys.v20119,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 178), mark31, mark178, template246, [
       (EN.Certificate.SharedKeys.v19383, maskMove478), (EN.Certificate.SharedKeys.v20132,
       maskMove1122)]⟩] (by checked_rfl)

end Representatives4000

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4032


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 179), mark31, mark179, template246, [
      (EN.Certificate.SharedKeys.v19398, maskMove478), (EN.Certificate.SharedKeys.v20129,
      maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 180), mark31, mark180, template246, [
       (EN.Certificate.SharedKeys.v19399, maskMove478), (EN.Certificate.SharedKeys.v20130,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 181), mark31, mark181, template247, [
       (EN.Certificate.SharedKeys.v19999, maskMove489), (EN.Certificate.SharedKeys.v20226,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 182), mark31, mark182, template247, [
       (EN.Certificate.SharedKeys.v20004, maskMove489), (EN.Certificate.SharedKeys.v20229,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 183), mark31, mark183, template247, [
       (EN.Certificate.SharedKeys.v20005, maskMove489), (EN.Certificate.SharedKeys.v20230,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 184), mark31, mark184, template247, [
       (EN.Certificate.SharedKeys.v20008, maskMove489), (EN.Certificate.SharedKeys.v20231,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 185), mark31, mark185, template247, [
       (EN.Certificate.SharedKeys.v20001, maskMove490), (EN.Certificate.SharedKeys.v20209,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 186), mark31, mark186, template247, [
       (EN.Certificate.SharedKeys.v20006, maskMove489), (EN.Certificate.SharedKeys.v20221,
       maskMove1131)]⟩,
     ⟨(blockIndex 31), (blockIndex 187), mark31, mark187, template247, [
       (EN.Certificate.SharedKeys.v20007, maskMove489), (EN.Certificate.SharedKeys.v20222,
       maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 188), mark31, mark188, template248, [
       (EN.Certificate.SharedKeys.v20019, maskMove492), (EN.Certificate.SharedKeys.v20265,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 189), mark31, mark189, template248, [
       (EN.Certificate.SharedKeys.v20024, maskMove492), (EN.Certificate.SharedKeys.v20268,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 190), mark31, mark190, template248, [
       (EN.Certificate.SharedKeys.v20025, maskMove492), (EN.Certificate.SharedKeys.v20269,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 191), mark31, mark191, template248, [
       (EN.Certificate.SharedKeys.v20015, maskMove492), (EN.Certificate.SharedKeys.v20241,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 192), mark31, mark192, template248, [
       (EN.Certificate.SharedKeys.v20028, maskMove492), (EN.Certificate.SharedKeys.v20270,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 193), mark31, mark193, template248, [
       (EN.Certificate.SharedKeys.v20021, maskMove493), (EN.Certificate.SharedKeys.v20248,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 194), mark31, mark194, template248, [
       (EN.Certificate.SharedKeys.v20026, maskMove492), (EN.Certificate.SharedKeys.v20260,
       maskMove1137)]⟩,
     ⟨(blockIndex 31), (blockIndex 195), mark31, mark195, template248, [
       (EN.Certificate.SharedKeys.v20027, maskMove492), (EN.Certificate.SharedKeys.v20261,
       maskMove1138)]⟩,
     ⟨(blockIndex 31), (blockIndex 196), mark31, mark196, template249, [
       (EN.Certificate.SharedKeys.v18979, maskMove523), (EN.Certificate.SharedKeys.v20156,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), mark31, mark197, template249, [
       (EN.Certificate.SharedKeys.v18977, maskMove523), (EN.Certificate.SharedKeys.v20159,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), mark31, mark198, template249, [
       (EN.Certificate.SharedKeys.v18978, maskMove523), (EN.Certificate.SharedKeys.v20160,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), mark31, mark199, template249, [
       (EN.Certificate.SharedKeys.v18970, maskMove523), (EN.Certificate.SharedKeys.v20161,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 200), mark31, mark200, template249, [
       (EN.Certificate.SharedKeys.v18965, maskMove523), (EN.Certificate.SharedKeys.v20139,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 201), mark31, mark201, template249, [
       (EN.Certificate.SharedKeys.v18980, maskMove523), (EN.Certificate.SharedKeys.v20151,
       maskMove1199)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), mark31, mark202, template249, [
       (EN.Certificate.SharedKeys.v18981, maskMove523), (EN.Certificate.SharedKeys.v20152,
       maskMove1200)]⟩,
     ⟨(blockIndex 31), (blockIndex 203), mark31, mark203, template250, [
       (EN.Certificate.SharedKeys.v19459, maskMove528), (EN.Certificate.SharedKeys.v20195,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), mark31, mark204, template250, [
       (EN.Certificate.SharedKeys.v19457, maskMove528), (EN.Certificate.SharedKeys.v20198,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), mark31, mark205, template250, [
       (EN.Certificate.SharedKeys.v19458, maskMove528), (EN.Certificate.SharedKeys.v20199,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), mark31, mark206, template250, [
       (EN.Certificate.SharedKeys.v19454, maskMove528), (EN.Certificate.SharedKeys.v20171,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 207), mark31, mark207, template250, [
       (EN.Certificate.SharedKeys.v19445, maskMove528), (EN.Certificate.SharedKeys.v20200,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), mark31, mark208, template250, [
       (EN.Certificate.SharedKeys.v19439, maskMove528), (EN.Certificate.SharedKeys.v20178,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), mark31, mark209, template250, [
       (EN.Certificate.SharedKeys.v19460, maskMove528), (EN.Certificate.SharedKeys.v20190,
       maskMove1202)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), mark31, mark210, template250, [
       (EN.Certificate.SharedKeys.v19461, maskMove528), (EN.Certificate.SharedKeys.v20191,
       maskMove1203)]⟩] (by checked_rfl)

end Representatives4032

namespace Representatives4064


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 211), mark31, mark211, template251, [
      (EN.Certificate.SharedKeys.v20054, maskMove539), (EN.Certificate.SharedKeys.v20304,
      maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), mark31, mark212, template251, [
       (EN.Certificate.SharedKeys.v20057, maskMove539), (EN.Certificate.SharedKeys.v20307,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), mark31, mark213, template251, [
       (EN.Certificate.SharedKeys.v20058, maskMove539), (EN.Certificate.SharedKeys.v20308,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), mark31, mark214, template251, [
       (EN.Certificate.SharedKeys.v20059, maskMove539), (EN.Certificate.SharedKeys.v20309,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 215), mark31, mark215, template251, [
       (EN.Certificate.SharedKeys.v20043, maskMove539), (EN.Certificate.SharedKeys.v20287,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), mark31, mark216, template251, [
       (EN.Certificate.SharedKeys.v20037, maskMove539), (EN.Certificate.SharedKeys.v20280,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), mark31, mark217, template251, [
       (EN.Certificate.SharedKeys.v20049, maskMove539), (EN.Certificate.SharedKeys.v20299,
       maskMove1215)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), mark31, mark218, template251, [
       (EN.Certificate.SharedKeys.v20050, maskMove540), (EN.Certificate.SharedKeys.v20300,
       maskMove1216)]⟩,
     ⟨(blockIndex 31), (blockIndex 219), mark31, mark219, template252, [
       (EN.Certificate.SharedKeys.v20093, maskMove542), (EN.Certificate.SharedKeys.v20352,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), mark31, mark220, template252, [
       (EN.Certificate.SharedKeys.v20096, maskMove542), (EN.Certificate.SharedKeys.v20355,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), mark31, mark221, template252, [
       (EN.Certificate.SharedKeys.v20097, maskMove542), (EN.Certificate.SharedKeys.v20356,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 222), mark31, mark222, template252, [
       (EN.Certificate.SharedKeys.v20069, maskMove542), (EN.Certificate.SharedKeys.v20320,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 223), mark31, mark223, template252, [
       (EN.Certificate.SharedKeys.v20098, maskMove542), (EN.Certificate.SharedKeys.v20357,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), mark31, mark224, template252, [
       (EN.Certificate.SharedKeys.v20082, maskMove542), (EN.Certificate.SharedKeys.v20335,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), mark31, mark225, template252, [
       (EN.Certificate.SharedKeys.v20076, maskMove542), (EN.Certificate.SharedKeys.v20328,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 226), mark31, mark226, template252, [
       (EN.Certificate.SharedKeys.v20088, maskMove542), (EN.Certificate.SharedKeys.v20347,
       maskMove1220)]⟩,
     ⟨(blockIndex 31), (blockIndex 227), mark31, mark227, template252, [
       (EN.Certificate.SharedKeys.v20089, maskMove543), (EN.Certificate.SharedKeys.v20348,
       maskMove1221)]⟩,
     ⟨(blockIndex 34), (blockIndex 34), mark34, mark34, template209, [
       (EN.Certificate.SharedKeys.v00866, maskMove0)]⟩,
     ⟨(blockIndex 34), (blockIndex 35), mark34, mark35, template210, [
       (EN.Certificate.SharedKeys.v03953, maskMove18)]⟩,
     ⟨(blockIndex 34), (blockIndex 36), mark34, mark36, template210, [
       (EN.Certificate.SharedKeys.v03959, maskMove18)]⟩,
     ⟨(blockIndex 34), (blockIndex 37), mark34, mark37, template211, [
       (EN.Certificate.SharedKeys.v04090, maskMove20)]⟩,
     ⟨(blockIndex 34), (blockIndex 38), mark34, mark38, template211, [
       (EN.Certificate.SharedKeys.v04114, maskMove20)]⟩,
     ⟨(blockIndex 34), (blockIndex 40), mark34, mark40, template211, [
       (EN.Certificate.SharedKeys.v04096, maskMove22)]⟩,
     ⟨(blockIndex 34), (blockIndex 41), mark34, mark41, template211, [
       (EN.Certificate.SharedKeys.v04120, maskMove20)]⟩,
     ⟨(blockIndex 34), (blockIndex 42), mark34, mark42, template211, [
       (EN.Certificate.SharedKeys.v04125, maskMove20)]⟩,
     ⟨(blockIndex 34), (blockIndex 43), mark34, mark43, template212, [
       (EN.Certificate.SharedKeys.v04506, maskMove24)]⟩,
     ⟨(blockIndex 34), (blockIndex 44), mark34, mark44, template212, [
       (EN.Certificate.SharedKeys.v04529, maskMove24)]⟩,
     ⟨(blockIndex 34), (blockIndex 46), mark34, mark46, template212, [
       (EN.Certificate.SharedKeys.v04541, maskMove24)]⟩,
     ⟨(blockIndex 34), (blockIndex 47), mark34, mark47, template212, [
       (EN.Certificate.SharedKeys.v04546, maskMove26)]⟩,
     ⟨(blockIndex 34), (blockIndex 48), mark34, mark48, template212, [
       (EN.Certificate.SharedKeys.v04552, maskMove24)]⟩,
     ⟨(blockIndex 34), (blockIndex 49), mark34, mark49, template213, [
       (EN.Certificate.SharedKeys.v04586, maskMove28)]⟩,
     ⟨(blockIndex 34), (blockIndex 50), mark34, mark50, template213, [
       (EN.Certificate.SharedKeys.v04616, maskMove28)]⟩] (by checked_rfl)

end Representatives4064

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4096


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 52), mark34, mark52, template213, [
      (EN.Certificate.SharedKeys.v04592, maskMove30)]⟩,
     ⟨(blockIndex 34), (blockIndex 53), mark34, mark53, template213, [
       (EN.Certificate.SharedKeys.v04633, maskMove28)]⟩,
     ⟨(blockIndex 34), (blockIndex 54), mark34, mark54, template213, [
       (EN.Certificate.SharedKeys.v04627, maskMove28)]⟩,
     ⟨(blockIndex 34), (blockIndex 55), mark34, mark55, template213, [
       (EN.Certificate.SharedKeys.v04639, maskMove28)]⟩,
     ⟨(blockIndex 34), (blockIndex 56), mark34, mark56, template214, [
       (EN.Certificate.SharedKeys.v00791, maskMove1)]⟩,
     ⟨(blockIndex 34), (blockIndex 57), mark34, mark57, template215, [
       (EN.Certificate.SharedKeys.v04715, maskMove32)]⟩,
     ⟨(blockIndex 34), (blockIndex 58), mark34, mark58, template214, [
       (EN.Certificate.SharedKeys.v00847, maskMove0)]⟩,
     ⟨(blockIndex 34), (blockIndex 59), mark34, mark59, template215, [
       (EN.Certificate.SharedKeys.v04723, maskMove33)]⟩,
     ⟨(blockIndex 34), (blockIndex 60), mark34, mark60, template214, [
       (EN.Certificate.SharedKeys.v00846, maskMove1)]⟩,
     ⟨(blockIndex 34), (blockIndex 61), mark34, mark61, template215, [
       (EN.Certificate.SharedKeys.v04734, maskMove32)]⟩,
     ⟨(blockIndex 34), (blockIndex 62), mark34, mark62, template214, [
       (EN.Certificate.SharedKeys.v00865, maskMove1)]⟩,
     ⟨(blockIndex 34), (blockIndex 63), mark34, mark63, template215, [
       (EN.Certificate.SharedKeys.v04741, maskMove32)]⟩,
     ⟨(blockIndex 34), (blockIndex 64), mark34, mark64, template215, [
       (EN.Certificate.SharedKeys.v04748, maskMove32)]⟩,
     ⟨(blockIndex 34), (blockIndex 65), mark34, mark65, template216, [
       (EN.Certificate.SharedKeys.v04772, maskMove34)]⟩,
     ⟨(blockIndex 34), (blockIndex 66), mark34, mark66, template216, [
       (EN.Certificate.SharedKeys.v04804, maskMove34)]⟩,
     ⟨(blockIndex 34), (blockIndex 67), mark34, mark67, template216, [
       (EN.Certificate.SharedKeys.v04824, maskMove34)]⟩,
     ⟨(blockIndex 34), (blockIndex 68), mark34, mark68, template216, [
       (EN.Certificate.SharedKeys.v04804, maskMove35)]⟩,
     ⟨(blockIndex 34), (blockIndex 69), mark34, mark69, template216, [
       (EN.Certificate.SharedKeys.v04836, maskMove34)]⟩,
     ⟨(blockIndex 34), (blockIndex 70), mark34, mark70, template216, [
       (EN.Certificate.SharedKeys.v04842, maskMove34)]⟩,
     ⟨(blockIndex 34), (blockIndex 71), mark34, mark71, template217, [
       (EN.Certificate.SharedKeys.v05002, maskMove37)]⟩,
     ⟨(blockIndex 34), (blockIndex 72), mark34, mark72, template217, [
       (EN.Certificate.SharedKeys.v05032, maskMove36)]⟩,
     ⟨(blockIndex 34), (blockIndex 73), mark34, mark73, template217, [
       (EN.Certificate.SharedKeys.v05052, maskMove37)]⟩,
     ⟨(blockIndex 34), (blockIndex 74), mark34, mark74, template217, [
       (EN.Certificate.SharedKeys.v05045, maskMove37)]⟩,
     ⟨(blockIndex 34), (blockIndex 75), mark34, mark75, template217, [
       (EN.Certificate.SharedKeys.v05020, maskMove37)]⟩,
     ⟨(blockIndex 34), (blockIndex 76), mark34, mark76, template217, [
       (EN.Certificate.SharedKeys.v05056, maskMove37)]⟩,
     ⟨(blockIndex 34), (blockIndex 77), mark34, mark77, template218, [
       (EN.Certificate.SharedKeys.v05250, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 78), mark34, mark78, template218, [
       (EN.Certificate.SharedKeys.v05327, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 79), mark34, mark79, template218, [
       (EN.Certificate.SharedKeys.v05355, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 80), mark34, mark80, template218, [
       (EN.Certificate.SharedKeys.v05292, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 81), mark34, mark81, template218, [
       (EN.Certificate.SharedKeys.v05390, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 82), mark34, mark82, template218, [
       (EN.Certificate.SharedKeys.v05376, maskMove38)]⟩,
     ⟨(blockIndex 34), (blockIndex 83), mark34, mark83, template218, [
       (EN.Certificate.SharedKeys.v05397, maskMove38)]⟩] (by checked_rfl)

end Representatives4096

namespace Representatives4128


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 84), mark34, mark84, template219, [
      (EN.Certificate.SharedKeys.v05446, maskMove39)]⟩,
     ⟨(blockIndex 34), (blockIndex 85), mark34, mark85, template219, [
       (EN.Certificate.SharedKeys.v05440, maskMove40)]⟩,
     ⟨(blockIndex 34), (blockIndex 86), mark34, mark86, template219, [
       (EN.Certificate.SharedKeys.v05464, maskMove40)]⟩,
     ⟨(blockIndex 34), (blockIndex 87), mark34, mark87, template219, [
       (EN.Certificate.SharedKeys.v05483, maskMove40)]⟩,
     ⟨(blockIndex 34), (blockIndex 88), mark34, mark88, template219, [
       (EN.Certificate.SharedKeys.v05476, maskMove40)]⟩,
     ⟨(blockIndex 34), (blockIndex 89), mark34, mark89, template219, [
       (EN.Certificate.SharedKeys.v05488, maskMove39)]⟩,
     ⟨(blockIndex 34), (blockIndex 90), mark34, mark90, template220, [
       (EN.Certificate.SharedKeys.v05578, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 91), mark34, mark91, template220, [
       (EN.Certificate.SharedKeys.v05613, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 92), mark34, mark92, template220, [
       (EN.Certificate.SharedKeys.v05641, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 93), mark34, mark93, template220, [
       (EN.Certificate.SharedKeys.v05536, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 94), mark34, mark94, template220, [
       (EN.Certificate.SharedKeys.v05683, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 95), mark34, mark95, template220, [
       (EN.Certificate.SharedKeys.v05662, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 96), mark34, mark96, template220, [
       (EN.Certificate.SharedKeys.v05676, maskMove41)]⟩,
     ⟨(blockIndex 34), (blockIndex 97), mark34, mark97, template221, [
       (EN.Certificate.SharedKeys.v06252, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 98), mark34, mark98, template221, [
       (EN.Certificate.SharedKeys.v06294, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 99), mark34, mark99, template221, [
       (EN.Certificate.SharedKeys.v06329, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 100), mark34, mark100, template221, [
       (EN.Certificate.SharedKeys.v06399, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 101), mark34, mark101, template221, [
       (EN.Certificate.SharedKeys.v06357, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 102), mark34, mark102, template221, [
       (EN.Certificate.SharedKeys.v06378, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 103), mark34, mark103, template221, [
       (EN.Certificate.SharedKeys.v06392, maskMove42)]⟩,
     ⟨(blockIndex 34), (blockIndex 104), mark34, mark104, template222, [
       (EN.Certificate.SharedKeys.v06504, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 105), mark34, mark105, template222, [
       (EN.Certificate.SharedKeys.v06546, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 106), mark34, mark106, template222, [
       (EN.Certificate.SharedKeys.v06581, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 107), mark34, mark107, template222, [
       (EN.Certificate.SharedKeys.v06455, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 108), mark34, mark108, template222, [
       (EN.Certificate.SharedKeys.v06651, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 109), mark34, mark109, template222, [
       (EN.Certificate.SharedKeys.v06609, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 110), mark34, mark110, template222, [
       (EN.Certificate.SharedKeys.v06630, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 111), mark34, mark111, template222, [
       (EN.Certificate.SharedKeys.v06644, maskMove43)]⟩,
     ⟨(blockIndex 34), (blockIndex 168), mark34, mark168, template223, [
       (EN.Certificate.SharedKeys.v07033, maskMove56)]⟩,
     ⟨(blockIndex 34), (blockIndex 169), mark34, mark169, template223, [
       (EN.Certificate.SharedKeys.v07067, maskMove56)]⟩,
     ⟨(blockIndex 34), (blockIndex 171), mark34, mark171, template223, [
       (EN.Certificate.SharedKeys.v07093, maskMove56)]⟩,
     ⟨(blockIndex 34), (blockIndex 172), mark34, mark172, template223, [
       (EN.Certificate.SharedKeys.v07087, maskMove56)]⟩] (by checked_rfl)

end Representatives4128

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4160


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 174), mark34, mark174, template224, [
      (EN.Certificate.SharedKeys.v07151, maskMove58)]⟩,
     ⟨(blockIndex 34), (blockIndex 175), mark34, mark175, template224, [
       (EN.Certificate.SharedKeys.v07185, maskMove58)]⟩,
     ⟨(blockIndex 34), (blockIndex 177), mark34, mark177, template224, [
       (EN.Certificate.SharedKeys.v07125, maskMove58)]⟩,
     ⟨(blockIndex 34), (blockIndex 178), mark34, mark178, template224, [
       (EN.Certificate.SharedKeys.v07211, maskMove58)]⟩,
     ⟨(blockIndex 34), (blockIndex 179), mark34, mark179, template224, [
       (EN.Certificate.SharedKeys.v07205, maskMove58)]⟩,
     ⟨(blockIndex 34), (blockIndex 181), mark34, mark181, template225, [
       (EN.Certificate.SharedKeys.v07434, maskMove60)]⟩,
     ⟨(blockIndex 34), (blockIndex 182), mark34, mark182, template225, [
       (EN.Certificate.SharedKeys.v07465, maskMove60)]⟩,
     ⟨(blockIndex 34), (blockIndex 184), mark34, mark184, template225, [
       (EN.Certificate.SharedKeys.v07471, maskMove60)]⟩,
     ⟨(blockIndex 34), (blockIndex 185), mark34, mark185, template225, [
       (EN.Certificate.SharedKeys.v07434, maskMove62)]⟩,
     ⟨(blockIndex 34), (blockIndex 186), mark34, mark186, template225, [
       (EN.Certificate.SharedKeys.v07465, maskMove62)]⟩,
     ⟨(blockIndex 34), (blockIndex 188), mark34, mark188, template226, [
       (EN.Certificate.SharedKeys.v07524, maskMove64)]⟩,
     ⟨(blockIndex 34), (blockIndex 189), mark34, mark189, template226, [
       (EN.Certificate.SharedKeys.v07555, maskMove64)]⟩,
     ⟨(blockIndex 34), (blockIndex 191), mark34, mark191, template226, [
       (EN.Certificate.SharedKeys.v07494, maskMove64)]⟩,
     ⟨(blockIndex 34), (blockIndex 192), mark34, mark192, template226, [
       (EN.Certificate.SharedKeys.v07561, maskMove64)]⟩,
     ⟨(blockIndex 34), (blockIndex 193), mark34, mark193, template226, [
       (EN.Certificate.SharedKeys.v07524, maskMove66)]⟩,
     ⟨(blockIndex 34), (blockIndex 194), mark34, mark194, template226, [
       (EN.Certificate.SharedKeys.v07555, maskMove66)]⟩,
     ⟨(blockIndex 34), (blockIndex 196), mark34, mark196, template227, [
       (EN.Certificate.SharedKeys.v07591, maskMove68)]⟩,
     ⟨(blockIndex 34), (blockIndex 197), mark34, mark197, template227, [
       (EN.Certificate.SharedKeys.v07620, maskMove68)]⟩,
     ⟨(blockIndex 34), (blockIndex 199), mark34, mark199, template227, [
       (EN.Certificate.SharedKeys.v07625, maskMove70)]⟩,
     ⟨(blockIndex 34), (blockIndex 200), mark34, mark200, template227, [
       (EN.Certificate.SharedKeys.v07590, maskMove70)]⟩,
     ⟨(blockIndex 34), (blockIndex 201), mark34, mark201, template227, [
       (EN.Certificate.SharedKeys.v07619, maskMove70)]⟩,
     ⟨(blockIndex 34), (blockIndex 203), mark34, mark203, template228, [
       (EN.Certificate.SharedKeys.v07675, maskMove72)]⟩,
     ⟨(blockIndex 34), (blockIndex 204), mark34, mark204, template228, [
       (EN.Certificate.SharedKeys.v07704, maskMove72)]⟩,
     ⟨(blockIndex 34), (blockIndex 206), mark34, mark206, template228, [
       (EN.Certificate.SharedKeys.v07646, maskMove74)]⟩,
     ⟨(blockIndex 34), (blockIndex 207), mark34, mark207, template228, [
       (EN.Certificate.SharedKeys.v07709, maskMove74)]⟩,
     ⟨(blockIndex 34), (blockIndex 208), mark34, mark208, template228, [
       (EN.Certificate.SharedKeys.v07674, maskMove74)]⟩,
     ⟨(blockIndex 34), (blockIndex 209), mark34, mark209, template228, [
       (EN.Certificate.SharedKeys.v07703, maskMove74)]⟩,
     ⟨(blockIndex 34), (blockIndex 211), mark34, mark211, template229, [
       (EN.Certificate.SharedKeys.v07837, maskMove76)]⟩,
     ⟨(blockIndex 34), (blockIndex 212), mark34, mark212, template229, [
       (EN.Certificate.SharedKeys.v07857, maskMove76)]⟩,
     ⟨(blockIndex 34), (blockIndex 214), mark34, mark214, template229, [
       (EN.Certificate.SharedKeys.v07863, maskMove76)]⟩,
     ⟨(blockIndex 34), (blockIndex 215), mark34, mark215, template229, [
       (EN.Certificate.SharedKeys.v07745, maskMove76)]⟩,
     ⟨(blockIndex 34), (blockIndex 216), mark34, mark216, template229, [
       (EN.Certificate.SharedKeys.v07777, maskMove76)]⟩] (by checked_rfl)

end Representatives4160

namespace Representatives4192


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 217), mark34, mark217, template229, [
      (EN.Certificate.SharedKeys.v07818, maskMove76)]⟩,
     ⟨(blockIndex 34), (blockIndex 219), mark34, mark219, template230, [
       (EN.Certificate.SharedKeys.v08037, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 220), mark34, mark220, template230, [
       (EN.Certificate.SharedKeys.v08057, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 222), mark34, mark222, template230, [
       (EN.Certificate.SharedKeys.v07907, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 223), mark34, mark223, template230, [
       (EN.Certificate.SharedKeys.v08063, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 224), mark34, mark224, template230, [
       (EN.Certificate.SharedKeys.v07945, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 225), mark34, mark225, template230, [
       (EN.Certificate.SharedKeys.v07977, maskMove78)]⟩,
     ⟨(blockIndex 34), (blockIndex 226), mark34, mark226, template230, [
       (EN.Certificate.SharedKeys.v08018, maskMove78)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template231, [
       (EN.Certificate.SharedKeys.v16015, maskMove133), (EN.Certificate.SharedKeys.v16524,
       maskMove791)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), mark35, mark36, template231, [
       (EN.Certificate.SharedKeys.v16016, maskMove134), (EN.Certificate.SharedKeys.v16522,
       maskMove792)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), mark35, mark37, template233, [
       (EN.Certificate.SharedKeys.v16035, maskMove135), (EN.Certificate.SharedKeys.v16561,
       maskMove793)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), mark35, mark38, template233, [
       (EN.Certificate.SharedKeys.v16040, maskMove135), (EN.Certificate.SharedKeys.v16567,
       maskMove793)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), mark35, mark40, template233, [
       (EN.Certificate.SharedKeys.v16036, maskMove136), (EN.Certificate.SharedKeys.v16555,
       maskMove793)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), mark35, mark41, template233, [
       (EN.Certificate.SharedKeys.v16042, maskMove135), (EN.Certificate.SharedKeys.v16576,
       maskMove793)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), mark35, mark42, template233, [
       (EN.Certificate.SharedKeys.v16043, maskMove135), (EN.Certificate.SharedKeys.v16571,
       maskMove793)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), mark35, mark43, template234, [
       (EN.Certificate.SharedKeys.v16417, maskMove143), (EN.Certificate.SharedKeys.v17770,
       maskMove796)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), mark35, mark44, template234, [
       (EN.Certificate.SharedKeys.v16423, maskMove143), (EN.Certificate.SharedKeys.v17775,
       maskMove796)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), mark35, mark46, template234, [
       (EN.Certificate.SharedKeys.v16427, maskMove143), (EN.Certificate.SharedKeys.v17780,
       maskMove796)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), mark35, mark47, template234, [
       (EN.Certificate.SharedKeys.v16430, maskMove143), (EN.Certificate.SharedKeys.v17782,
       maskMove796)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), mark35, mark48, template234, [
       (EN.Certificate.SharedKeys.v16428, maskMove143), (EN.Certificate.SharedKeys.v17778,
       maskMove796)]⟩,
     ⟨(blockIndex 35), (blockIndex 49), mark35, mark49, template235, [
       (EN.Certificate.SharedKeys.v16469, maskMove145), (EN.Certificate.SharedKeys.v17799,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 50), mark35, mark50, template235, [
       (EN.Certificate.SharedKeys.v16475, maskMove145), (EN.Certificate.SharedKeys.v17806,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 52), mark35, mark52, template235, [
       (EN.Certificate.SharedKeys.v16470, maskMove146), (EN.Certificate.SharedKeys.v17792,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), mark35, mark53, template235, [
       (EN.Certificate.SharedKeys.v16478, maskMove145), (EN.Certificate.SharedKeys.v17820,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), mark35, mark54, template235, [
       (EN.Certificate.SharedKeys.v16481, maskMove145), (EN.Certificate.SharedKeys.v17815,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 55), mark35, mark55, template235, [
       (EN.Certificate.SharedKeys.v16479, maskMove145), (EN.Certificate.SharedKeys.v17811,
       maskMove802)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template236, [
       (EN.Certificate.SharedKeys.v03911, maskMove19)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template237, [
       (EN.Certificate.SharedKeys.v16681, maskMove182), (EN.Certificate.SharedKeys.v18206,
       maskMove838)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), mark35, mark58, template236, [
       (EN.Certificate.SharedKeys.v03937, maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), mark35, mark59, template237, [
       (EN.Certificate.SharedKeys.v16676, maskMove182), (EN.Certificate.SharedKeys.v18204,
       maskMove839)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), mark35, mark60, template236, [
       (EN.Certificate.SharedKeys.v03936, maskMove19)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template237, [
       (EN.Certificate.SharedKeys.v16685, maskMove182), (EN.Certificate.SharedKeys.v18209,
       maskMove839)]⟩] (by checked_rfl)

end Representatives4192

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4224


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template236, [
      (EN.Certificate.SharedKeys.v03950, maskMove19)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), mark35, mark63, template237, [
       (EN.Certificate.SharedKeys.v16688, maskMove182), (EN.Certificate.SharedKeys.v18214,
       maskMove839)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template237, [
       (EN.Certificate.SharedKeys.v16690, maskMove182), (EN.Certificate.SharedKeys.v18215,
       maskMove839)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template238, [
       (EN.Certificate.SharedKeys.v16731, maskMove185), (EN.Certificate.SharedKeys.v18230,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), mark35, mark66, template238, [
       (EN.Certificate.SharedKeys.v16726, maskMove185), (EN.Certificate.SharedKeys.v18236,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template238, [
       (EN.Certificate.SharedKeys.v16735, maskMove185), (EN.Certificate.SharedKeys.v18241,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template238, [
       (EN.Certificate.SharedKeys.v16726, maskMove186), (EN.Certificate.SharedKeys.v18223,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template238, [
       (EN.Certificate.SharedKeys.v16738, maskMove185), (EN.Certificate.SharedKeys.v18251,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template238, [
       (EN.Certificate.SharedKeys.v16740, maskMove185), (EN.Certificate.SharedKeys.v18248,
       maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), mark35, mark71, template239, [
       (EN.Certificate.SharedKeys.v18058, maskMove203), (EN.Certificate.SharedKeys.v19023,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template239, [
       (EN.Certificate.SharedKeys.v18064, maskMove203), (EN.Certificate.SharedKeys.v19030,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template239, [
       (EN.Certificate.SharedKeys.v18069, maskMove203), (EN.Certificate.SharedKeys.v19036,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template239, [
       (EN.Certificate.SharedKeys.v18073, maskMove203), (EN.Certificate.SharedKeys.v19050,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), mark35, mark75, template239, [
       (EN.Certificate.SharedKeys.v18075, maskMove203), (EN.Certificate.SharedKeys.v19041,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template239, [
       (EN.Certificate.SharedKeys.v18076, maskMove203), (EN.Certificate.SharedKeys.v19048,
       maskMove848)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template240, [
       (EN.Certificate.SharedKeys.v18130, maskMove206), (EN.Certificate.SharedKeys.v19068,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 78), mark35, mark78, template240, [
       (EN.Certificate.SharedKeys.v18136, maskMove206), (EN.Certificate.SharedKeys.v19075,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 79), mark35, mark79, template240, [
       (EN.Certificate.SharedKeys.v18141, maskMove206), (EN.Certificate.SharedKeys.v19081,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 80), mark35, mark80, template240, [
       (EN.Certificate.SharedKeys.v18123, maskMove206), (EN.Certificate.SharedKeys.v19060,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 81), mark35, mark81, template240, [
       (EN.Certificate.SharedKeys.v18145, maskMove206), (EN.Certificate.SharedKeys.v19095,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 82), mark35, mark82, template240, [
       (EN.Certificate.SharedKeys.v18147, maskMove206), (EN.Certificate.SharedKeys.v19086,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 83), mark35, mark83, template240, [
       (EN.Certificate.SharedKeys.v18148, maskMove206), (EN.Certificate.SharedKeys.v19093,
       maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 84), mark35, mark84, template241, [
       (EN.Certificate.SharedKeys.v16905, maskMove236), (EN.Certificate.SharedKeys.v18619,
       maskMove880)]⟩,
     ⟨(blockIndex 35), (blockIndex 85), mark35, mark85, template241, [
       (EN.Certificate.SharedKeys.v16900, maskMove236), (EN.Certificate.SharedKeys.v18617,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 86), mark35, mark86, template241, [
       (EN.Certificate.SharedKeys.v16906, maskMove237), (EN.Certificate.SharedKeys.v18623,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 87), mark35, mark87, template241, [
       (EN.Certificate.SharedKeys.v16903, maskMove237), (EN.Certificate.SharedKeys.v18631,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 88), mark35, mark88, template241, [
       (EN.Certificate.SharedKeys.v16897, maskMove237), (EN.Certificate.SharedKeys.v18626,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 89), mark35, mark89, template241, [
       (EN.Certificate.SharedKeys.v16907, maskMove237), (EN.Certificate.SharedKeys.v18632,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 90), mark35, mark90, template242, [
       (EN.Certificate.SharedKeys.v16951, maskMove240), (EN.Certificate.SharedKeys.v18649,
       maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 91), mark35, mark91, template242, [
       (EN.Certificate.SharedKeys.v16945, maskMove240), (EN.Certificate.SharedKeys.v18656,
       maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 92), mark35, mark92, template242, [
       (EN.Certificate.SharedKeys.v16956, maskMove240), (EN.Certificate.SharedKeys.v18662,
       maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 93), mark35, mark93, template242, [
       (EN.Certificate.SharedKeys.v16938, maskMove240), (EN.Certificate.SharedKeys.v18641,
       maskMove884)]⟩] (by checked_rfl)

end Representatives4224

namespace Representatives4256


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 94), mark35, mark94, template242, [
      (EN.Certificate.SharedKeys.v16963, maskMove240), (EN.Certificate.SharedKeys.v18677,
      maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 95), mark35, mark95, template242, [
       (EN.Certificate.SharedKeys.v16960, maskMove240), (EN.Certificate.SharedKeys.v18667,
       maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 96), mark35, mark96, template242, [
       (EN.Certificate.SharedKeys.v16965, maskMove240), (EN.Certificate.SharedKeys.v18674,
       maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 97), mark35, mark97, template243, [
       (EN.Certificate.SharedKeys.v18435, maskMove249), (EN.Certificate.SharedKeys.v19512,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 98), mark35, mark98, template243, [
       (EN.Certificate.SharedKeys.v18442, maskMove249), (EN.Certificate.SharedKeys.v19520,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 99), mark35, mark99, template243, [
       (EN.Certificate.SharedKeys.v18448, maskMove249), (EN.Certificate.SharedKeys.v19527,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 100), mark35, mark100, template243, [
       (EN.Certificate.SharedKeys.v18457, maskMove249), (EN.Certificate.SharedKeys.v19547,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 101), mark35, mark101, template243, [
       (EN.Certificate.SharedKeys.v18459, maskMove249), (EN.Certificate.SharedKeys.v19538,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 102), mark35, mark102, template243, [
       (EN.Certificate.SharedKeys.v18453, maskMove249), (EN.Certificate.SharedKeys.v19533,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 103), mark35, mark103, template243, [
       (EN.Certificate.SharedKeys.v18460, maskMove249), (EN.Certificate.SharedKeys.v19545,
       maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 104), mark35, mark104, template244, [
       (EN.Certificate.SharedKeys.v18525, maskMove252), (EN.Certificate.SharedKeys.v19567,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 105), mark35, mark105, template244, [
       (EN.Certificate.SharedKeys.v18532, maskMove252), (EN.Certificate.SharedKeys.v19575,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 106), mark35, mark106, template244, [
       (EN.Certificate.SharedKeys.v18538, maskMove252), (EN.Certificate.SharedKeys.v19582,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 107), mark35, mark107, template244, [
       (EN.Certificate.SharedKeys.v18517, maskMove252), (EN.Certificate.SharedKeys.v19558,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 108), mark35, mark108, template244, [
       (EN.Certificate.SharedKeys.v18547, maskMove252), (EN.Certificate.SharedKeys.v19602,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 109), mark35, mark109, template244, [
       (EN.Certificate.SharedKeys.v18549, maskMove252), (EN.Certificate.SharedKeys.v19593,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 110), mark35, mark110, template244, [
       (EN.Certificate.SharedKeys.v18543, maskMove252), (EN.Certificate.SharedKeys.v19588,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 111), mark35, mark111, template244, [
       (EN.Certificate.SharedKeys.v18550, maskMove252), (EN.Certificate.SharedKeys.v19600,
       maskMove895)]⟩,
     ⟨(blockIndex 35), (blockIndex 168), mark35, mark168, template245, [
       (EN.Certificate.SharedKeys.v18923, maskMove473), (EN.Certificate.SharedKeys.v20108,
       maskMove1119)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), mark35, mark169, template245, [
       (EN.Certificate.SharedKeys.v18922, maskMove473), (EN.Certificate.SharedKeys.v20114,
       maskMove1119)]⟩,
     ⟨(blockIndex 35), (blockIndex 171), mark35, mark171, template245, [
       (EN.Certificate.SharedKeys.v18920, maskMove473), (EN.Certificate.SharedKeys.v20115,
       maskMove1120)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), mark35, mark172, template245, [
       (EN.Certificate.SharedKeys.v18924, maskMove473), (EN.Certificate.SharedKeys.v20113,
       maskMove1120)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), mark35, mark174, template246, [
       (EN.Certificate.SharedKeys.v19384, maskMove478), (EN.Certificate.SharedKeys.v20126,
       maskMove1122)]⟩,
     ⟨(blockIndex 35), (blockIndex 175), mark35, mark175, template246, [
       (EN.Certificate.SharedKeys.v19383, maskMove478), (EN.Certificate.SharedKeys.v20132,
       maskMove1122)]⟩,
     ⟨(blockIndex 35), (blockIndex 177), mark35, mark177, template246, [
       (EN.Certificate.SharedKeys.v19382, maskMove478), (EN.Certificate.SharedKeys.v20120,
       maskMove1123)]⟩,
     ⟨(blockIndex 35), (blockIndex 178), mark35, mark178, template246, [
       (EN.Certificate.SharedKeys.v19380, maskMove478), (EN.Certificate.SharedKeys.v20133,
       maskMove1123)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), mark35, mark179, template246, [
       (EN.Certificate.SharedKeys.v19385, maskMove478), (EN.Certificate.SharedKeys.v20131,
       maskMove1123)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), mark35, mark181, template247, [
       (EN.Certificate.SharedKeys.v20002, maskMove489), (EN.Certificate.SharedKeys.v20227,
       maskMove1131)]⟩,
     ⟨(blockIndex 35), (blockIndex 182), mark35, mark182, template247, [
       (EN.Certificate.SharedKeys.v20008, maskMove489), (EN.Certificate.SharedKeys.v20231,
       maskMove1131)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), mark35, mark184, template247, [
       (EN.Certificate.SharedKeys.v20010, maskMove489), (EN.Certificate.SharedKeys.v20233,
       maskMove1131)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), mark35, mark185, template247, [
       (EN.Certificate.SharedKeys.v20002, maskMove490), (EN.Certificate.SharedKeys.v20210,
       maskMove1131)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), mark35, mark186, template247, [
       (EN.Certificate.SharedKeys.v20008, maskMove490), (EN.Certificate.SharedKeys.v20223,
       maskMove1131)]⟩] (by checked_rfl)

end Representatives4256

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4288


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 188), mark35, mark188, template248, [
      (EN.Certificate.SharedKeys.v20022, maskMove492), (EN.Certificate.SharedKeys.v20266,
      maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 189), mark35, mark189, template248, [
       (EN.Certificate.SharedKeys.v20028, maskMove492), (EN.Certificate.SharedKeys.v20270,
       maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), mark35, mark191, template248, [
       (EN.Certificate.SharedKeys.v20016, maskMove492), (EN.Certificate.SharedKeys.v20242,
       maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), mark35, mark192, template248, [
       (EN.Certificate.SharedKeys.v20030, maskMove492), (EN.Certificate.SharedKeys.v20272,
       maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 193), mark35, mark193, template248, [
       (EN.Certificate.SharedKeys.v20022, maskMove493), (EN.Certificate.SharedKeys.v20249,
       maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 194), mark35, mark194, template248, [
       (EN.Certificate.SharedKeys.v20028, maskMove493), (EN.Certificate.SharedKeys.v20262,
       maskMove1137)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), mark35, mark196, template249, [
       (EN.Certificate.SharedKeys.v18971, maskMove523), (EN.Certificate.SharedKeys.v20157,
       maskMove1199)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), mark35, mark197, template249, [
       (EN.Certificate.SharedKeys.v18970, maskMove523), (EN.Certificate.SharedKeys.v20161,
       maskMove1199)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), mark35, mark199, template249, [
       (EN.Certificate.SharedKeys.v18968, maskMove523), (EN.Certificate.SharedKeys.v20163,
       maskMove1199)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), mark35, mark200, template249, [
       (EN.Certificate.SharedKeys.v18963, maskMove523), (EN.Certificate.SharedKeys.v20140,
       maskMove1199)]⟩,
     ⟨(blockIndex 35), (blockIndex 201), mark35, mark201, template249, [
       (EN.Certificate.SharedKeys.v18972, maskMove523), (EN.Certificate.SharedKeys.v20153,
       maskMove1199)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), mark35, mark203, template250, [
       (EN.Certificate.SharedKeys.v19446, maskMove528), (EN.Certificate.SharedKeys.v20196,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), mark35, mark204, template250, [
       (EN.Certificate.SharedKeys.v19445, maskMove528), (EN.Certificate.SharedKeys.v20200,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), mark35, mark206, template250, [
       (EN.Certificate.SharedKeys.v19444, maskMove528), (EN.Certificate.SharedKeys.v20172,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 207), mark35, mark207, template250, [
       (EN.Certificate.SharedKeys.v19442, maskMove528), (EN.Certificate.SharedKeys.v20202,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), mark35, mark208, template250, [
       (EN.Certificate.SharedKeys.v19436, maskMove528), (EN.Certificate.SharedKeys.v20179,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 209), mark35, mark209, template250, [
       (EN.Certificate.SharedKeys.v19447, maskMove528), (EN.Certificate.SharedKeys.v20192,
       maskMove1202)]⟩,
     ⟨(blockIndex 35), (blockIndex 211), mark35, mark211, template251, [
       (EN.Certificate.SharedKeys.v20055, maskMove539), (EN.Certificate.SharedKeys.v20305,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), mark35, mark212, template251, [
       (EN.Certificate.SharedKeys.v20059, maskMove539), (EN.Certificate.SharedKeys.v20309,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), mark35, mark214, template251, [
       (EN.Certificate.SharedKeys.v20061, maskMove539), (EN.Certificate.SharedKeys.v20311,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), mark35, mark215, template251, [
       (EN.Certificate.SharedKeys.v20044, maskMove539), (EN.Certificate.SharedKeys.v20288,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), mark35, mark216, template251, [
       (EN.Certificate.SharedKeys.v20038, maskMove539), (EN.Certificate.SharedKeys.v20281,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), mark35, mark217, template251, [
       (EN.Certificate.SharedKeys.v20051, maskMove539), (EN.Certificate.SharedKeys.v20301,
       maskMove1215)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), mark35, mark219, template252, [
       (EN.Certificate.SharedKeys.v20094, maskMove542), (EN.Certificate.SharedKeys.v20353,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 220), mark35, mark220, template252, [
       (EN.Certificate.SharedKeys.v20098, maskMove542), (EN.Certificate.SharedKeys.v20357,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), mark35, mark222, template252, [
       (EN.Certificate.SharedKeys.v20070, maskMove542), (EN.Certificate.SharedKeys.v20321,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), mark35, mark223, template252, [
       (EN.Certificate.SharedKeys.v20100, maskMove542), (EN.Certificate.SharedKeys.v20359,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), mark35, mark224, template252, [
       (EN.Certificate.SharedKeys.v20083, maskMove542), (EN.Certificate.SharedKeys.v20336,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 225), mark35, mark225, template252, [
       (EN.Certificate.SharedKeys.v20077, maskMove542), (EN.Certificate.SharedKeys.v20329,
       maskMove1220)]⟩,
     ⟨(blockIndex 35), (blockIndex 226), mark35, mark226, template252, [
       (EN.Certificate.SharedKeys.v20090, maskMove542), (EN.Certificate.SharedKeys.v20349,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), mark36, mark36, template231, [
       (EN.Certificate.SharedKeys.v16020, maskMove133), (EN.Certificate.SharedKeys.v16521,
       maskMove791)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), mark36, mark37, template233, [
       (EN.Certificate.SharedKeys.v16037, maskMove135), (EN.Certificate.SharedKeys.v16560,
       maskMove793)]⟩] (by checked_rfl)

end Representatives4288

namespace Representatives4320


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 38), mark36, mark38, template233, [
      (EN.Certificate.SharedKeys.v16041, maskMove135), (EN.Certificate.SharedKeys.v16566,
      maskMove793)]⟩,
     ⟨(blockIndex 36), (blockIndex 40), mark36, mark40, template233, [
       (EN.Certificate.SharedKeys.v16037, maskMove136), (EN.Certificate.SharedKeys.v16554,
       maskMove793)]⟩,
     ⟨(blockIndex 36), (blockIndex 41), mark36, mark41, template233, [
       (EN.Certificate.SharedKeys.v16044, maskMove135), (EN.Certificate.SharedKeys.v16574,
       maskMove793)]⟩,
     ⟨(blockIndex 36), (blockIndex 42), mark36, mark42, template233, [
       (EN.Certificate.SharedKeys.v16044, maskMove136), (EN.Certificate.SharedKeys.v16570,
       maskMove793)]⟩,
     ⟨(blockIndex 36), (blockIndex 43), mark36, mark43, template234, [
       (EN.Certificate.SharedKeys.v16419, maskMove143), (EN.Certificate.SharedKeys.v17771,
       maskMove796)]⟩,
     ⟨(blockIndex 36), (blockIndex 44), mark36, mark44, template234, [
       (EN.Certificate.SharedKeys.v16425, maskMove143), (EN.Certificate.SharedKeys.v17776,
       maskMove796)]⟩,
     ⟨(blockIndex 36), (blockIndex 46), mark36, mark46, template234, [
       (EN.Certificate.SharedKeys.v16429, maskMove143), (EN.Certificate.SharedKeys.v17781,
       maskMove796)]⟩,
     ⟨(blockIndex 36), (blockIndex 47), mark36, mark47, template234, [
       (EN.Certificate.SharedKeys.v16435, maskMove143), (EN.Certificate.SharedKeys.v17783,
       maskMove797)]⟩,
     ⟨(blockIndex 36), (blockIndex 48), mark36, mark48, template234, [
       (EN.Certificate.SharedKeys.v16432, maskMove143), (EN.Certificate.SharedKeys.v17779,
       maskMove796)]⟩,
     ⟨(blockIndex 36), (blockIndex 49), mark36, mark49, template235, [
       (EN.Certificate.SharedKeys.v16471, maskMove145), (EN.Certificate.SharedKeys.v17800,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 50), mark36, mark50, template235, [
       (EN.Certificate.SharedKeys.v16476, maskMove145), (EN.Certificate.SharedKeys.v17807,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 52), mark36, mark52, template235, [
       (EN.Certificate.SharedKeys.v16471, maskMove146), (EN.Certificate.SharedKeys.v17793,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 53), mark36, mark53, template235, [
       (EN.Certificate.SharedKeys.v16480, maskMove145), (EN.Certificate.SharedKeys.v17821,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 54), mark36, mark54, template235, [
       (EN.Certificate.SharedKeys.v16483, maskMove145), (EN.Certificate.SharedKeys.v17816,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 55), mark36, mark55, template235, [
       (EN.Certificate.SharedKeys.v16480, maskMove146), (EN.Certificate.SharedKeys.v17812,
       maskMove802)]⟩,
     ⟨(blockIndex 36), (blockIndex 56), mark36, mark56, template236, [
       (EN.Certificate.SharedKeys.v03917, maskMove19)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), mark36, mark57, template237, [
       (EN.Certificate.SharedKeys.v16682, maskMove182), (EN.Certificate.SharedKeys.v18205,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 58), mark36, mark58, template236, [
       (EN.Certificate.SharedKeys.v03944, maskMove18)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), mark36, mark59, template237, [
       (EN.Certificate.SharedKeys.v16677, maskMove182), (EN.Certificate.SharedKeys.v18203,
       maskMove839)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), mark36, mark60, template236, [
       (EN.Certificate.SharedKeys.v03943, maskMove19)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), mark36, mark61, template237, [
       (EN.Certificate.SharedKeys.v16686, maskMove182), (EN.Certificate.SharedKeys.v18208,
       maskMove839)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), mark36, mark62, template236, [
       (EN.Certificate.SharedKeys.v03956, maskMove19)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), mark36, mark63, template237, [
       (EN.Certificate.SharedKeys.v16689, maskMove182), (EN.Certificate.SharedKeys.v18211,
       maskMove839)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), mark36, mark64, template237, [
       (EN.Certificate.SharedKeys.v16692, maskMove182), (EN.Certificate.SharedKeys.v18213,
       maskMove839)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), mark36, mark65, template238, [
       (EN.Certificate.SharedKeys.v16732, maskMove185), (EN.Certificate.SharedKeys.v18229,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), mark36, mark66, template238, [
       (EN.Certificate.SharedKeys.v16727, maskMove185), (EN.Certificate.SharedKeys.v18235,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), mark36, mark67, template238, [
       (EN.Certificate.SharedKeys.v16736, maskMove185), (EN.Certificate.SharedKeys.v18240,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), mark36, mark68, template238, [
       (EN.Certificate.SharedKeys.v16727, maskMove186), (EN.Certificate.SharedKeys.v18222,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), mark36, mark69, template238, [
       (EN.Certificate.SharedKeys.v16739, maskMove185), (EN.Certificate.SharedKeys.v18250,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), mark36, mark70, template238, [
       (EN.Certificate.SharedKeys.v16742, maskMove185), (EN.Certificate.SharedKeys.v18247,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), mark36, mark71, template239, [
       (EN.Certificate.SharedKeys.v18059, maskMove203), (EN.Certificate.SharedKeys.v19024,
       maskMove848)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), mark36, mark72, template239, [
       (EN.Certificate.SharedKeys.v18065, maskMove203), (EN.Certificate.SharedKeys.v19031,
       maskMove848)]⟩] (by checked_rfl)

end Representatives4320

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4352


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 73), mark36, mark73, template239, [
      (EN.Certificate.SharedKeys.v18070, maskMove203), (EN.Certificate.SharedKeys.v19037,
      maskMove848)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), mark36, mark74, template239, [
       (EN.Certificate.SharedKeys.v18074, maskMove203), (EN.Certificate.SharedKeys.v19051,
       maskMove848)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), mark36, mark75, template239, [
       (EN.Certificate.SharedKeys.v18078, maskMove203), (EN.Certificate.SharedKeys.v19042,
       maskMove848)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), mark36, mark76, template239, [
       (EN.Certificate.SharedKeys.v18079, maskMove203), (EN.Certificate.SharedKeys.v19049,
       maskMove848)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), mark36, mark77, template240, [
       (EN.Certificate.SharedKeys.v18131, maskMove206), (EN.Certificate.SharedKeys.v19069,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 78), mark36, mark78, template240, [
       (EN.Certificate.SharedKeys.v18137, maskMove206), (EN.Certificate.SharedKeys.v19076,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 79), mark36, mark79, template240, [
       (EN.Certificate.SharedKeys.v18142, maskMove206), (EN.Certificate.SharedKeys.v19082,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 80), mark36, mark80, template240, [
       (EN.Certificate.SharedKeys.v18124, maskMove206), (EN.Certificate.SharedKeys.v19061,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 81), mark36, mark81, template240, [
       (EN.Certificate.SharedKeys.v18146, maskMove206), (EN.Certificate.SharedKeys.v19096,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 82), mark36, mark82, template240, [
       (EN.Certificate.SharedKeys.v18150, maskMove206), (EN.Certificate.SharedKeys.v19087,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 83), mark36, mark83, template240, [
       (EN.Certificate.SharedKeys.v18151, maskMove206), (EN.Certificate.SharedKeys.v19094,
       maskMove851)]⟩,
     ⟨(blockIndex 36), (blockIndex 84), mark36, mark84, template241, [
       (EN.Certificate.SharedKeys.v16906, maskMove236), (EN.Certificate.SharedKeys.v18618,
       maskMove880)]⟩,
     ⟨(blockIndex 36), (blockIndex 85), mark36, mark85, template241, [
       (EN.Certificate.SharedKeys.v16901, maskMove236), (EN.Certificate.SharedKeys.v18616,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 86), mark36, mark86, template241, [
       (EN.Certificate.SharedKeys.v16909, maskMove236), (EN.Certificate.SharedKeys.v18622,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 87), mark36, mark87, template241, [
       (EN.Certificate.SharedKeys.v16904, maskMove237), (EN.Certificate.SharedKeys.v18628,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 88), mark36, mark88, template241, [
       (EN.Certificate.SharedKeys.v16898, maskMove237), (EN.Certificate.SharedKeys.v18625,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 89), mark36, mark89, template241, [
       (EN.Certificate.SharedKeys.v16910, maskMove237), (EN.Certificate.SharedKeys.v18630,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 90), mark36, mark90, template242, [
       (EN.Certificate.SharedKeys.v16952, maskMove240), (EN.Certificate.SharedKeys.v18648,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 91), mark36, mark91, template242, [
       (EN.Certificate.SharedKeys.v16946, maskMove240), (EN.Certificate.SharedKeys.v18655,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 92), mark36, mark92, template242, [
       (EN.Certificate.SharedKeys.v16957, maskMove240), (EN.Certificate.SharedKeys.v18661,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 93), mark36, mark93, template242, [
       (EN.Certificate.SharedKeys.v16939, maskMove240), (EN.Certificate.SharedKeys.v18640,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 94), mark36, mark94, template242, [
       (EN.Certificate.SharedKeys.v16964, maskMove240), (EN.Certificate.SharedKeys.v18676,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 95), mark36, mark95, template242, [
       (EN.Certificate.SharedKeys.v16961, maskMove240), (EN.Certificate.SharedKeys.v18666,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 96), mark36, mark96, template242, [
       (EN.Certificate.SharedKeys.v16967, maskMove240), (EN.Certificate.SharedKeys.v18673,
       maskMove884)]⟩,
     ⟨(blockIndex 36), (blockIndex 97), mark36, mark97, template243, [
       (EN.Certificate.SharedKeys.v18436, maskMove249), (EN.Certificate.SharedKeys.v19513,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 98), mark36, mark98, template243, [
       (EN.Certificate.SharedKeys.v18443, maskMove249), (EN.Certificate.SharedKeys.v19521,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 99), mark36, mark99, template243, [
       (EN.Certificate.SharedKeys.v18449, maskMove249), (EN.Certificate.SharedKeys.v19528,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 100), mark36, mark100, template243, [
       (EN.Certificate.SharedKeys.v18458, maskMove249), (EN.Certificate.SharedKeys.v19548,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 101), mark36, mark101, template243, [
       (EN.Certificate.SharedKeys.v18462, maskMove249), (EN.Certificate.SharedKeys.v19539,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 102), mark36, mark102, template243, [
       (EN.Certificate.SharedKeys.v18454, maskMove249), (EN.Certificate.SharedKeys.v19534,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 103), mark36, mark103, template243, [
       (EN.Certificate.SharedKeys.v18463, maskMove249), (EN.Certificate.SharedKeys.v19546,
       maskMove892)]⟩,
     ⟨(blockIndex 36), (blockIndex 104), mark36, mark104, template244, [
       (EN.Certificate.SharedKeys.v18526, maskMove252), (EN.Certificate.SharedKeys.v19568,
       maskMove895)]⟩] (by checked_rfl)

end Representatives4352

namespace Representatives4384


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 105), mark36, mark105, template244, [
      (EN.Certificate.SharedKeys.v18533, maskMove252), (EN.Certificate.SharedKeys.v19576,
      maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 106), mark36, mark106, template244, [
       (EN.Certificate.SharedKeys.v18539, maskMove252), (EN.Certificate.SharedKeys.v19583,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 107), mark36, mark107, template244, [
       (EN.Certificate.SharedKeys.v18518, maskMove252), (EN.Certificate.SharedKeys.v19559,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 108), mark36, mark108, template244, [
       (EN.Certificate.SharedKeys.v18548, maskMove252), (EN.Certificate.SharedKeys.v19603,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 109), mark36, mark109, template244, [
       (EN.Certificate.SharedKeys.v18552, maskMove252), (EN.Certificate.SharedKeys.v19594,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 110), mark36, mark110, template244, [
       (EN.Certificate.SharedKeys.v18544, maskMove252), (EN.Certificate.SharedKeys.v19589,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 111), mark36, mark111, template244, [
       (EN.Certificate.SharedKeys.v18553, maskMove252), (EN.Certificate.SharedKeys.v19601,
       maskMove895)]⟩,
     ⟨(blockIndex 36), (blockIndex 168), mark36, mark168, template245, [
       (EN.Certificate.SharedKeys.v18927, maskMove473), (EN.Certificate.SharedKeys.v20107,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 169), mark36, mark169, template245, [
       (EN.Certificate.SharedKeys.v18926, maskMove473), (EN.Certificate.SharedKeys.v20113,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 171), mark36, mark171, template245, [
       (EN.Certificate.SharedKeys.v18921, maskMove473), (EN.Certificate.SharedKeys.v20116,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 172), mark36, mark172, template245, [
       (EN.Certificate.SharedKeys.v18928, maskMove473), (EN.Certificate.SharedKeys.v20114,
       maskMove1120)]⟩,
     ⟨(blockIndex 36), (blockIndex 174), mark36, mark174, template246, [
       (EN.Certificate.SharedKeys.v19389, maskMove478), (EN.Certificate.SharedKeys.v20125,
       maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 175), mark36, mark175, template246, [
       (EN.Certificate.SharedKeys.v19388, maskMove478), (EN.Certificate.SharedKeys.v20131,
       maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 177), mark36, mark177, template246, [
       (EN.Certificate.SharedKeys.v19387, maskMove478), (EN.Certificate.SharedKeys.v20120,
       maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 178), mark36, mark178, template246, [
       (EN.Certificate.SharedKeys.v19381, maskMove478), (EN.Certificate.SharedKeys.v20134,
       maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 179), mark36, mark179, template246, [
       (EN.Certificate.SharedKeys.v19390, maskMove478), (EN.Certificate.SharedKeys.v20132,
       maskMove1123)]⟩,
     ⟨(blockIndex 36), (blockIndex 181), mark36, mark181, template247, [
       (EN.Certificate.SharedKeys.v20003, maskMove489), (EN.Certificate.SharedKeys.v20228,
       maskMove1131)]⟩,
     ⟨(blockIndex 36), (blockIndex 182), mark36, mark182, template247, [
       (EN.Certificate.SharedKeys.v20009, maskMove489), (EN.Certificate.SharedKeys.v20232,
       maskMove1131)]⟩,
     ⟨(blockIndex 36), (blockIndex 184), mark36, mark184, template247, [
       (EN.Certificate.SharedKeys.v20011, maskMove489), (EN.Certificate.SharedKeys.v20234,
       maskMove1131)]⟩,
     ⟨(blockIndex 36), (blockIndex 185), mark36, mark185, template247, [
       (EN.Certificate.SharedKeys.v20003, maskMove490), (EN.Certificate.SharedKeys.v20211,
       maskMove1131)]⟩,
     ⟨(blockIndex 36), (blockIndex 186), mark36, mark186, template247, [
       (EN.Certificate.SharedKeys.v20009, maskMove490), (EN.Certificate.SharedKeys.v20224,
       maskMove1131)]⟩,
     ⟨(blockIndex 36), (blockIndex 188), mark36, mark188, template248, [
       (EN.Certificate.SharedKeys.v20023, maskMove492), (EN.Certificate.SharedKeys.v20267,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 189), mark36, mark189, template248, [
       (EN.Certificate.SharedKeys.v20029, maskMove492), (EN.Certificate.SharedKeys.v20271,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 191), mark36, mark191, template248, [
       (EN.Certificate.SharedKeys.v20017, maskMove492), (EN.Certificate.SharedKeys.v20243,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 192), mark36, mark192, template248, [
       (EN.Certificate.SharedKeys.v20031, maskMove492), (EN.Certificate.SharedKeys.v20273,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 193), mark36, mark193, template248, [
       (EN.Certificate.SharedKeys.v20023, maskMove493), (EN.Certificate.SharedKeys.v20250,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 194), mark36, mark194, template248, [
       (EN.Certificate.SharedKeys.v20029, maskMove493), (EN.Certificate.SharedKeys.v20263,
       maskMove1137)]⟩,
     ⟨(blockIndex 36), (blockIndex 196), mark36, mark196, template249, [
       (EN.Certificate.SharedKeys.v18975, maskMove523), (EN.Certificate.SharedKeys.v20158,
       maskMove1199)]⟩,
     ⟨(blockIndex 36), (blockIndex 197), mark36, mark197, template249, [
       (EN.Certificate.SharedKeys.v18974, maskMove523), (EN.Certificate.SharedKeys.v20162,
       maskMove1199)]⟩,
     ⟨(blockIndex 36), (blockIndex 199), mark36, mark199, template249, [
       (EN.Certificate.SharedKeys.v18969, maskMove523), (EN.Certificate.SharedKeys.v20164,
       maskMove1199)]⟩,
     ⟨(blockIndex 36), (blockIndex 200), mark36, mark200, template249, [
       (EN.Certificate.SharedKeys.v18964, maskMove523), (EN.Certificate.SharedKeys.v20141,
       maskMove1199)]⟩,
     ⟨(blockIndex 36), (blockIndex 201), mark36, mark201, template249, [
       (EN.Certificate.SharedKeys.v18976, maskMove523), (EN.Certificate.SharedKeys.v20154,
       maskMove1199)]⟩] (by checked_rfl)

end Representatives4384

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4416


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 203), mark36, mark203, template250, [
      (EN.Certificate.SharedKeys.v19451, maskMove528), (EN.Certificate.SharedKeys.v20197,
      maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 204), mark36, mark204, template250, [
       (EN.Certificate.SharedKeys.v19450, maskMove528), (EN.Certificate.SharedKeys.v20201,
       maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 206), mark36, mark206, template250, [
       (EN.Certificate.SharedKeys.v19449, maskMove528), (EN.Certificate.SharedKeys.v20173,
       maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 207), mark36, mark207, template250, [
       (EN.Certificate.SharedKeys.v19443, maskMove528), (EN.Certificate.SharedKeys.v20203,
       maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 208), mark36, mark208, template250, [
       (EN.Certificate.SharedKeys.v19437, maskMove528), (EN.Certificate.SharedKeys.v20180,
       maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 209), mark36, mark209, template250, [
       (EN.Certificate.SharedKeys.v19452, maskMove528), (EN.Certificate.SharedKeys.v20193,
       maskMove1202)]⟩,
     ⟨(blockIndex 36), (blockIndex 211), mark36, mark211, template251, [
       (EN.Certificate.SharedKeys.v20056, maskMove539), (EN.Certificate.SharedKeys.v20306,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 212), mark36, mark212, template251, [
       (EN.Certificate.SharedKeys.v20060, maskMove539), (EN.Certificate.SharedKeys.v20310,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 214), mark36, mark214, template251, [
       (EN.Certificate.SharedKeys.v20062, maskMove539), (EN.Certificate.SharedKeys.v20312,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 215), mark36, mark215, template251, [
       (EN.Certificate.SharedKeys.v20045, maskMove539), (EN.Certificate.SharedKeys.v20289,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 216), mark36, mark216, template251, [
       (EN.Certificate.SharedKeys.v20039, maskMove539), (EN.Certificate.SharedKeys.v20282,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 217), mark36, mark217, template251, [
       (EN.Certificate.SharedKeys.v20052, maskMove539), (EN.Certificate.SharedKeys.v20302,
       maskMove1215)]⟩,
     ⟨(blockIndex 36), (blockIndex 219), mark36, mark219, template252, [
       (EN.Certificate.SharedKeys.v20095, maskMove542), (EN.Certificate.SharedKeys.v20354,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 220), mark36, mark220, template252, [
       (EN.Certificate.SharedKeys.v20099, maskMove542), (EN.Certificate.SharedKeys.v20358,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 222), mark36, mark222, template252, [
       (EN.Certificate.SharedKeys.v20071, maskMove542), (EN.Certificate.SharedKeys.v20322,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 223), mark36, mark223, template252, [
       (EN.Certificate.SharedKeys.v20101, maskMove542), (EN.Certificate.SharedKeys.v20360,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 224), mark36, mark224, template252, [
       (EN.Certificate.SharedKeys.v20084, maskMove542), (EN.Certificate.SharedKeys.v20337,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 225), mark36, mark225, template252, [
       (EN.Certificate.SharedKeys.v20078, maskMove542), (EN.Certificate.SharedKeys.v20330,
       maskMove1220)]⟩,
     ⟨(blockIndex 36), (blockIndex 226), mark36, mark226, template252, [
       (EN.Certificate.SharedKeys.v20091, maskMove542), (EN.Certificate.SharedKeys.v20350,
       maskMove1220)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), mark37, mark37, template271, [
       (EN.Certificate.SharedKeys.v16065, maskMove137), (EN.Certificate.SharedKeys.v16624,
       maskMove794)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), mark37, mark38, template271, [
       (EN.Certificate.SharedKeys.v16067, maskMove137), (EN.Certificate.SharedKeys.v16625,
       maskMove794)]⟩,
     ⟨(blockIndex 37), (blockIndex 40), mark37, mark40, template271, [
       (EN.Certificate.SharedKeys.v16066, maskMove138), (EN.Certificate.SharedKeys.v16618,
       maskMove795)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), mark37, mark41, template271, [
       (EN.Certificate.SharedKeys.v16068, maskMove137), (EN.Certificate.SharedKeys.v16627,
       maskMove794)]⟩,
     ⟨(blockIndex 37), (blockIndex 42), mark37, mark42, template271, [
       (EN.Certificate.SharedKeys.v16069, maskMove138), (EN.Certificate.SharedKeys.v16626,
       maskMove795)]⟩,
     ⟨(blockIndex 37), (blockIndex 43), mark37, mark43, template272, [
       (EN.Certificate.SharedKeys.v16550, maskMove144), (EN.Certificate.SharedKeys.v17851,
       maskMove798)]⟩,
     ⟨(blockIndex 37), (blockIndex 44), mark37, mark44, template272, [
       (EN.Certificate.SharedKeys.v16552, maskMove144), (EN.Certificate.SharedKeys.v17853,
       maskMove798)]⟩,
     ⟨(blockIndex 37), (blockIndex 46), mark37, mark46, template272, [
       (EN.Certificate.SharedKeys.v16553, maskMove144), (EN.Certificate.SharedKeys.v17855,
       maskMove798)]⟩,
     ⟨(blockIndex 37), (blockIndex 47), mark37, mark47, template272, [
       (EN.Certificate.SharedKeys.v16556, maskMove144), (EN.Certificate.SharedKeys.v17855,
       maskMove799)]⟩,
     ⟨(blockIndex 37), (blockIndex 48), mark37, mark48, template272, [
       (EN.Certificate.SharedKeys.v16554, maskMove144), (EN.Certificate.SharedKeys.v17854,
       maskMove798)]⟩,
     ⟨(blockIndex 37), (blockIndex 49), mark37, mark49, template273, [
       (EN.Certificate.SharedKeys.v16616, maskMove147), (EN.Certificate.SharedKeys.v17873,
       maskMove803)]⟩,
     ⟨(blockIndex 37), (blockIndex 50), mark37, mark50, template273, [
       (EN.Certificate.SharedKeys.v16619, maskMove147), (EN.Certificate.SharedKeys.v17875,
       maskMove803)]⟩,
     ⟨(blockIndex 37), (blockIndex 52), mark37, mark52, template273, [
       (EN.Certificate.SharedKeys.v16617, maskMove147), (EN.Certificate.SharedKeys.v17868,
       maskMove803)]⟩] (by checked_rfl)

end Representatives4416

namespace Representatives4448


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 53), mark37, mark53, template273, [
      (EN.Certificate.SharedKeys.v16620, maskMove147), (EN.Certificate.SharedKeys.v17879,
      maskMove803)]⟩,
     ⟨(blockIndex 37), (blockIndex 54), mark37, mark54, template273, [
       (EN.Certificate.SharedKeys.v16623, maskMove147), (EN.Certificate.SharedKeys.v17877,
       maskMove803)]⟩,
     ⟨(blockIndex 37), (blockIndex 55), mark37, mark55, template273, [
       (EN.Certificate.SharedKeys.v16621, maskMove147), (EN.Certificate.SharedKeys.v17876,
       maskMove803)]⟩,
     ⟨(blockIndex 37), (blockIndex 56), mark37, mark56, template274, [
       (EN.Certificate.SharedKeys.v04069, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 57), mark37, mark57, template275, [
       (EN.Certificate.SharedKeys.v16778, maskMove183), (EN.Certificate.SharedKeys.v18282,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 58), mark37, mark58, template274, [
       (EN.Certificate.SharedKeys.v04081, maskMove20)]⟩,
     ⟨(blockIndex 37), (blockIndex 59), mark37, mark59, template275, [
       (EN.Certificate.SharedKeys.v16774, maskMove183), (EN.Certificate.SharedKeys.v18283,
       maskMove841)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), mark37, mark60, template274, [
       (EN.Certificate.SharedKeys.v04080, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 61), mark37, mark61, template275, [
       (EN.Certificate.SharedKeys.v16780, maskMove183), (EN.Certificate.SharedKeys.v18284,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), mark37, mark62, template274, [
       (EN.Certificate.SharedKeys.v04087, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 63), mark37, mark63, template275, [
       (EN.Certificate.SharedKeys.v16781, maskMove183), (EN.Certificate.SharedKeys.v18288,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), mark37, mark64, template275, [
       (EN.Certificate.SharedKeys.v16783, maskMove183), (EN.Certificate.SharedKeys.v18286,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), mark37, mark65, template276, [
       (EN.Certificate.SharedKeys.v16821, maskMove187), (EN.Certificate.SharedKeys.v18315,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), mark37, mark66, template276, [
       (EN.Certificate.SharedKeys.v16817, maskMove187), (EN.Certificate.SharedKeys.v18316,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), mark37, mark67, template276, [
       (EN.Certificate.SharedKeys.v16823, maskMove187), (EN.Certificate.SharedKeys.v18317,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), mark37, mark68, template276, [
       (EN.Certificate.SharedKeys.v16817, maskMove188), (EN.Certificate.SharedKeys.v18300,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), mark37, mark69, template276, [
       (EN.Certificate.SharedKeys.v16824, maskMove187), (EN.Certificate.SharedKeys.v18321,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), mark37, mark70, template276, [
       (EN.Certificate.SharedKeys.v16826, maskMove187), (EN.Certificate.SharedKeys.v18319,
       maskMove843)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), mark37, mark71, template277, [
       (EN.Certificate.SharedKeys.v18277, maskMove204), (EN.Certificate.SharedKeys.v19198,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), mark37, mark72, template277, [
       (EN.Certificate.SharedKeys.v18278, maskMove204), (EN.Certificate.SharedKeys.v19200,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), mark37, mark73, template277, [
       (EN.Certificate.SharedKeys.v18279, maskMove204), (EN.Certificate.SharedKeys.v19201,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), mark37, mark74, template277, [
       (EN.Certificate.SharedKeys.v18280, maskMove204), (EN.Certificate.SharedKeys.v19205,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 75), mark37, mark75, template277, [
       (EN.Certificate.SharedKeys.v18280, maskMove205), (EN.Certificate.SharedKeys.v19202,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), mark37, mark76, template277, [
       (EN.Certificate.SharedKeys.v18281, maskMove205), (EN.Certificate.SharedKeys.v19204,
       maskMove849)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), mark37, mark77, template278, [
       (EN.Certificate.SharedKeys.v18307, maskMove207), (EN.Certificate.SharedKeys.v19232,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 78), mark37, mark78, template278, [
       (EN.Certificate.SharedKeys.v18309, maskMove207), (EN.Certificate.SharedKeys.v19234,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), mark37, mark79, template278, [
       (EN.Certificate.SharedKeys.v18310, maskMove207), (EN.Certificate.SharedKeys.v19235,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), mark37, mark80, template278, [
       (EN.Certificate.SharedKeys.v18299, maskMove207), (EN.Certificate.SharedKeys.v19226,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), mark37, mark81, template278, [
       (EN.Certificate.SharedKeys.v18313, maskMove207), (EN.Certificate.SharedKeys.v19239,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 82), mark37, mark82, template278, [
       (EN.Certificate.SharedKeys.v18311, maskMove207), (EN.Certificate.SharedKeys.v19236,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), mark37, mark83, template278, [
       (EN.Certificate.SharedKeys.v18312, maskMove207), (EN.Certificate.SharedKeys.v19238,
       maskMove852)]⟩,
     ⟨(blockIndex 37), (blockIndex 84), mark37, mark84, template279, [
       (EN.Certificate.SharedKeys.v17117, maskMove238), (EN.Certificate.SharedKeys.v18715,
       maskMove882)]⟩] (by checked_rfl)

end Representatives4448

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4480


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 85), mark37, mark85, template279, [
      (EN.Certificate.SharedKeys.v17112, maskMove238), (EN.Certificate.SharedKeys.v18716,
      maskMove883)]⟩,
     ⟨(blockIndex 37), (blockIndex 86), mark37, mark86, template279, [
       (EN.Certificate.SharedKeys.v17119, maskMove238), (EN.Certificate.SharedKeys.v18717,
       maskMove882)]⟩,
     ⟨(blockIndex 37), (blockIndex 87), mark37, mark87, template279, [
       (EN.Certificate.SharedKeys.v17121, maskMove238), (EN.Certificate.SharedKeys.v18722,
       maskMove882)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), mark37, mark88, template279, [
       (EN.Certificate.SharedKeys.v17120, maskMove238), (EN.Certificate.SharedKeys.v18718,
       maskMove882)]⟩,
     ⟨(blockIndex 37), (blockIndex 89), mark37, mark89, template279, [
       (EN.Certificate.SharedKeys.v17123, maskMove238), (EN.Certificate.SharedKeys.v18720,
       maskMove882)]⟩,
     ⟨(blockIndex 37), (blockIndex 90), mark37, mark90, template280, [
       (EN.Certificate.SharedKeys.v17179, maskMove241), (EN.Certificate.SharedKeys.v18755,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 91), mark37, mark91, template280, [
       (EN.Certificate.SharedKeys.v17174, maskMove241), (EN.Certificate.SharedKeys.v18756,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 92), mark37, mark92, template280, [
       (EN.Certificate.SharedKeys.v17181, maskMove241), (EN.Certificate.SharedKeys.v18757,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 93), mark37, mark93, template280, [
       (EN.Certificate.SharedKeys.v17168, maskMove241), (EN.Certificate.SharedKeys.v18738,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 94), mark37, mark94, template280, [
       (EN.Certificate.SharedKeys.v17183, maskMove241), (EN.Certificate.SharedKeys.v18762,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 95), mark37, mark95, template280, [
       (EN.Certificate.SharedKeys.v17182, maskMove241), (EN.Certificate.SharedKeys.v18758,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 96), mark37, mark96, template280, [
       (EN.Certificate.SharedKeys.v17185, maskMove241), (EN.Certificate.SharedKeys.v18760,
       maskMove885)]⟩,
     ⟨(blockIndex 37), (blockIndex 97), mark37, mark97, template281, [
       (EN.Certificate.SharedKeys.v18709, maskMove250), (EN.Certificate.SharedKeys.v19726,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 98), mark37, mark98, template281, [
       (EN.Certificate.SharedKeys.v18710, maskMove250), (EN.Certificate.SharedKeys.v19728,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 99), mark37, mark99, template281, [
       (EN.Certificate.SharedKeys.v18711, maskMove250), (EN.Certificate.SharedKeys.v19729,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 100), mark37, mark100, template281, [
       (EN.Certificate.SharedKeys.v18713, maskMove250), (EN.Certificate.SharedKeys.v19734,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 101), mark37, mark101, template281, [
       (EN.Certificate.SharedKeys.v18713, maskMove251), (EN.Certificate.SharedKeys.v19731,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 102), mark37, mark102, template281, [
       (EN.Certificate.SharedKeys.v18712, maskMove250), (EN.Certificate.SharedKeys.v19730,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 103), mark37, mark103, template281, [
       (EN.Certificate.SharedKeys.v18714, maskMove251), (EN.Certificate.SharedKeys.v19733,
       maskMove893)]⟩,
     ⟨(blockIndex 37), (blockIndex 104), mark37, mark104, template282, [
       (EN.Certificate.SharedKeys.v18746, maskMove253), (EN.Certificate.SharedKeys.v19768,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 105), mark37, mark105, template282, [
       (EN.Certificate.SharedKeys.v18748, maskMove253), (EN.Certificate.SharedKeys.v19770,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 106), mark37, mark106, template282, [
       (EN.Certificate.SharedKeys.v18749, maskMove253), (EN.Certificate.SharedKeys.v19771,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 107), mark37, mark107, template282, [
       (EN.Certificate.SharedKeys.v18737, maskMove253), (EN.Certificate.SharedKeys.v19761,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 108), mark37, mark108, template282, [
       (EN.Certificate.SharedKeys.v18753, maskMove253), (EN.Certificate.SharedKeys.v19776,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 109), mark37, mark109, template282, [
       (EN.Certificate.SharedKeys.v18751, maskMove253), (EN.Certificate.SharedKeys.v19773,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 110), mark37, mark110, template282, [
       (EN.Certificate.SharedKeys.v18750, maskMove253), (EN.Certificate.SharedKeys.v19772,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 111), mark37, mark111, template282, [
       (EN.Certificate.SharedKeys.v18752, maskMove253), (EN.Certificate.SharedKeys.v19775,
       maskMove896)]⟩,
     ⟨(blockIndex 37), (blockIndex 168), mark37, mark168, template283, [
       (EN.Certificate.SharedKeys.v19895, maskMove474), (EN.Certificate.SharedKeys.v20212,
       maskMove1121)]⟩,
     ⟨(blockIndex 37), (blockIndex 169), mark37, mark169, template283, [
       (EN.Certificate.SharedKeys.v19897, maskMove476), (EN.Certificate.SharedKeys.v20213,
       maskMove1121)]⟩,
     ⟨(blockIndex 37), (blockIndex 171), mark37, mark171, template283, [
       (EN.Certificate.SharedKeys.v19899, maskMove474), (EN.Certificate.SharedKeys.v20217,
       maskMove1121)]⟩,
     ⟨(blockIndex 37), (blockIndex 172), mark37, mark172, template283, [
       (EN.Certificate.SharedKeys.v19898, maskMove474), (EN.Certificate.SharedKeys.v20215,
       maskMove1121)]⟩,
     ⟨(blockIndex 37), (blockIndex 174), mark37, mark174, template284, [
       (EN.Certificate.SharedKeys.v19909, maskMove479), (EN.Certificate.SharedKeys.v20251,
       maskMove1124)]⟩] (by checked_rfl)

end Representatives4480

namespace Representatives4512


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 175), mark37, mark175, template284, [
      (EN.Certificate.SharedKeys.v19911, maskMove479), (EN.Certificate.SharedKeys.v20252,
      maskMove1124)]⟩,
     ⟨(blockIndex 37), (blockIndex 177), mark37, mark177, template284, [
       (EN.Certificate.SharedKeys.v19905, maskMove479), (EN.Certificate.SharedKeys.v20238,
       maskMove1124)]⟩,
     ⟨(blockIndex 37), (blockIndex 178), mark37, mark178, template284, [
       (EN.Certificate.SharedKeys.v19913, maskMove479), (EN.Certificate.SharedKeys.v20256,
       maskMove1124)]⟩,
     ⟨(blockIndex 37), (blockIndex 179), mark37, mark179, template284, [
       (EN.Certificate.SharedKeys.v19912, maskMove479), (EN.Certificate.SharedKeys.v20254,
       maskMove1124)]⟩,
     ⟨(blockIndex 37), (blockIndex 181), mark37, mark181, template285, [
       (EN.Certificate.SharedKeys.v20205, maskMove491), (EN.Certificate.SharedKeys.v20656,
       maskMove1133)]⟩,
     ⟨(blockIndex 37), (blockIndex 182), mark37, mark182, template285, [
       (EN.Certificate.SharedKeys.v20207, maskMove491), (EN.Certificate.SharedKeys.v20658,
       maskMove1133)]⟩,
     ⟨(blockIndex 37), (blockIndex 184), mark37, mark184, template285, [
       (EN.Certificate.SharedKeys.v20210, maskMove491), (EN.Certificate.SharedKeys.v20662,
       maskMove1133)]⟩,
     ⟨(blockIndex 37), (blockIndex 185), mark37, mark185, template285, [
       (EN.Certificate.SharedKeys.v20208, maskMove491), (EN.Certificate.SharedKeys.v20659,
       maskMove1133)]⟩,
     ⟨(blockIndex 37), (blockIndex 186), mark37, mark186, template285, [
       (EN.Certificate.SharedKeys.v20209, maskMove491), (EN.Certificate.SharedKeys.v20661,
       maskMove1133)]⟩,
     ⟨(blockIndex 37), (blockIndex 188), mark37, mark188, template286, [
       (EN.Certificate.SharedKeys.v20244, maskMove494), (EN.Certificate.SharedKeys.v20675,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 189), mark37, mark189, template286, [
       (EN.Certificate.SharedKeys.v20246, maskMove494), (EN.Certificate.SharedKeys.v20677,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 191), mark37, mark191, template286, [
       (EN.Certificate.SharedKeys.v20237, maskMove494), (EN.Certificate.SharedKeys.v20672,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 192), mark37, mark192, template286, [
       (EN.Certificate.SharedKeys.v20249, maskMove494), (EN.Certificate.SharedKeys.v20681,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 193), mark37, mark193, template286, [
       (EN.Certificate.SharedKeys.v20247, maskMove494), (EN.Certificate.SharedKeys.v20678,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 194), mark37, mark194, template286, [
       (EN.Certificate.SharedKeys.v20248, maskMove494), (EN.Certificate.SharedKeys.v20680,
       maskMove1139)]⟩,
     ⟨(blockIndex 37), (blockIndex 196), mark37, mark196, template287, [
       (EN.Certificate.SharedKeys.v19940, maskMove524), (EN.Certificate.SharedKeys.v20471,
       maskMove1201)]⟩,
     ⟨(blockIndex 37), (blockIndex 197), mark37, mark197, template287, [
       (EN.Certificate.SharedKeys.v19942, maskMove526), (EN.Certificate.SharedKeys.v20472,
       maskMove1201)]⟩,
     ⟨(blockIndex 37), (blockIndex 199), mark37, mark199, template287, [
       (EN.Certificate.SharedKeys.v19945, maskMove524), (EN.Certificate.SharedKeys.v20477,
       maskMove1201)]⟩,
     ⟨(blockIndex 37), (blockIndex 200), mark37, mark200, template287, [
       (EN.Certificate.SharedKeys.v19943, maskMove524), (EN.Certificate.SharedKeys.v20473,
       maskMove1201)]⟩,
     ⟨(blockIndex 37), (blockIndex 201), mark37, mark201, template287, [
       (EN.Certificate.SharedKeys.v19944, maskMove524), (EN.Certificate.SharedKeys.v20475,
       maskMove1201)]⟩,
     ⟨(blockIndex 37), (blockIndex 203), mark37, mark203, template288, [
       (EN.Certificate.SharedKeys.v19958, maskMove529), (EN.Certificate.SharedKeys.v20519,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 204), mark37, mark204, template288, [
       (EN.Certificate.SharedKeys.v19960, maskMove529), (EN.Certificate.SharedKeys.v20520,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 206), mark37, mark206, template288, [
       (EN.Certificate.SharedKeys.v19953, maskMove529), (EN.Certificate.SharedKeys.v20504,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 207), mark37, mark207, template288, [
       (EN.Certificate.SharedKeys.v19963, maskMove529), (EN.Certificate.SharedKeys.v20525,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 208), mark37, mark208, template288, [
       (EN.Certificate.SharedKeys.v19961, maskMove529), (EN.Certificate.SharedKeys.v20521,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 209), mark37, mark209, template288, [
       (EN.Certificate.SharedKeys.v19962, maskMove529), (EN.Certificate.SharedKeys.v20523,
       maskMove1204)]⟩,
     ⟨(blockIndex 37), (blockIndex 211), mark37, mark211, template289, [
       (EN.Certificate.SharedKeys.v20463, maskMove541), (EN.Certificate.SharedKeys.v20710,
       maskMove1217)]⟩,
     ⟨(blockIndex 37), (blockIndex 212), mark37, mark212, template289, [
       (EN.Certificate.SharedKeys.v20465, maskMove541), (EN.Certificate.SharedKeys.v20712,
       maskMove1217)]⟩,
     ⟨(blockIndex 37), (blockIndex 214), mark37, mark214, template289, [
       (EN.Certificate.SharedKeys.v20469, maskMove541), (EN.Certificate.SharedKeys.v20713,
       maskMove1217)]⟩,
     ⟨(blockIndex 37), (blockIndex 215), mark37, mark215, template289, [
       (EN.Certificate.SharedKeys.v20467, maskMove541), (EN.Certificate.SharedKeys.v20699,
       maskMove1217)]⟩,
     ⟨(blockIndex 37), (blockIndex 216), mark37, mark216, template289, [
       (EN.Certificate.SharedKeys.v20466, maskMove541), (EN.Certificate.SharedKeys.v20693,
       maskMove1217)]⟩,
     ⟨(blockIndex 37), (blockIndex 217), mark37, mark217, template289, [
       (EN.Certificate.SharedKeys.v20468, maskMove541), (EN.Certificate.SharedKeys.v20706,
       maskMove1217)]⟩] (by checked_rfl)

end Representatives4512

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4544


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 219), mark37, mark219, template290, [
      (EN.Certificate.SharedKeys.v20511, maskMove544), (EN.Certificate.SharedKeys.v20747,
      maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 220), mark37, mark220, template290, [
       (EN.Certificate.SharedKeys.v20513, maskMove544), (EN.Certificate.SharedKeys.v20749,
       maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 222), mark37, mark222, template290, [
       (EN.Certificate.SharedKeys.v20503, maskMove544), (EN.Certificate.SharedKeys.v20724,
       maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 223), mark37, mark223, template290, [
       (EN.Certificate.SharedKeys.v20517, maskMove544), (EN.Certificate.SharedKeys.v20750,
       maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 224), mark37, mark224, template290, [
       (EN.Certificate.SharedKeys.v20515, maskMove544), (EN.Certificate.SharedKeys.v20736,
       maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 225), mark37, mark225, template290, [
       (EN.Certificate.SharedKeys.v20514, maskMove544), (EN.Certificate.SharedKeys.v20730,
       maskMove1222)]⟩,
     ⟨(blockIndex 37), (blockIndex 226), mark37, mark226, template290, [
       (EN.Certificate.SharedKeys.v20516, maskMove544), (EN.Certificate.SharedKeys.v20743,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), mark38, mark38, template271, [
       (EN.Certificate.SharedKeys.v16070, maskMove137), (EN.Certificate.SharedKeys.v16629,
       maskMove794)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), mark38, mark39, template271, [
       (EN.Certificate.SharedKeys.v16071, maskMove137), (EN.Certificate.SharedKeys.v16630,
       maskMove794)]⟩,
     ⟨(blockIndex 38), (blockIndex 40), mark38, mark40, template271, [
       (EN.Certificate.SharedKeys.v16067, maskMove140), (EN.Certificate.SharedKeys.v16619,
       maskMove795)]⟩,
     ⟨(blockIndex 38), (blockIndex 41), mark38, mark41, template271, [
       (EN.Certificate.SharedKeys.v16072, maskMove137), (EN.Certificate.SharedKeys.v16632,
       maskMove794)]⟩,
     ⟨(blockIndex 38), (blockIndex 42), mark38, mark42, template271, [
       (EN.Certificate.SharedKeys.v16072, maskMove140), (EN.Certificate.SharedKeys.v16631,
       maskMove795)]⟩,
     ⟨(blockIndex 38), (blockIndex 43), mark38, mark43, template272, [
       (EN.Certificate.SharedKeys.v16552, maskMove144), (EN.Certificate.SharedKeys.v17853,
       maskMove798)]⟩,
     ⟨(blockIndex 38), (blockIndex 44), mark38, mark44, template272, [
       (EN.Certificate.SharedKeys.v16563, maskMove144), (EN.Certificate.SharedKeys.v17857,
       maskMove798)]⟩,
     ⟨(blockIndex 38), (blockIndex 45), mark38, mark45, template272, [
       (EN.Certificate.SharedKeys.v16564, maskMove144), (EN.Certificate.SharedKeys.v17858,
       maskMove798)]⟩,
     ⟨(blockIndex 38), (blockIndex 46), mark38, mark46, template272, [
       (EN.Certificate.SharedKeys.v16565, maskMove144), (EN.Certificate.SharedKeys.v17860,
       maskMove798)]⟩,
     ⟨(blockIndex 38), (blockIndex 47), mark38, mark47, template272, [
       (EN.Certificate.SharedKeys.v16568, maskMove144), (EN.Certificate.SharedKeys.v17860,
       maskMove799)]⟩,
     ⟨(blockIndex 38), (blockIndex 48), mark38, mark48, template272, [
       (EN.Certificate.SharedKeys.v16566, maskMove144), (EN.Certificate.SharedKeys.v17859,
       maskMove798)]⟩,
     ⟨(blockIndex 38), (blockIndex 49), mark38, mark49, template273, [
       (EN.Certificate.SharedKeys.v16619, maskMove147), (EN.Certificate.SharedKeys.v17875,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 50), mark38, mark50, template273, [
       (EN.Certificate.SharedKeys.v16629, maskMove147), (EN.Certificate.SharedKeys.v17881,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 51), mark38, mark51, template273, [
       (EN.Certificate.SharedKeys.v16630, maskMove147), (EN.Certificate.SharedKeys.v17882,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 52), mark38, mark52, template273, [
       (EN.Certificate.SharedKeys.v16619, maskMove148), (EN.Certificate.SharedKeys.v17869,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 53), mark38, mark53, template273, [
       (EN.Certificate.SharedKeys.v16631, maskMove147), (EN.Certificate.SharedKeys.v17885,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 54), mark38, mark54, template273, [
       (EN.Certificate.SharedKeys.v16633, maskMove147), (EN.Certificate.SharedKeys.v17884,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 55), mark38, mark55, template273, [
       (EN.Certificate.SharedKeys.v16631, maskMove148), (EN.Certificate.SharedKeys.v17883,
       maskMove803)]⟩,
     ⟨(blockIndex 38), (blockIndex 56), mark38, mark56, template274, [
       (EN.Certificate.SharedKeys.v04081, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 57), mark38, mark57, template275, [
       (EN.Certificate.SharedKeys.v16774, maskMove183), (EN.Certificate.SharedKeys.v18283,
       maskMove841)]⟩,
     ⟨(blockIndex 38), (blockIndex 58), mark38, mark58, template274, [
       (EN.Certificate.SharedKeys.v04100, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 59), mark38, mark59, template275, [
       (EN.Certificate.SharedKeys.v16773, maskMove183), (EN.Certificate.SharedKeys.v18282,
       maskMove841)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), mark38, mark60, template274, [
       (EN.Certificate.SharedKeys.v04105, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), mark38, mark61, template275, [
       (EN.Certificate.SharedKeys.v16775, maskMove183), (EN.Certificate.SharedKeys.v18284,
       maskMove841)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), mark38, mark62, template274, [
       (EN.Certificate.SharedKeys.v04111, maskMove20)]⟩] (by checked_rfl)

end Representatives4544

namespace Representatives4576


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 63), mark38, mark63, template275, [
      (EN.Certificate.SharedKeys.v16776, maskMove183), (EN.Certificate.SharedKeys.v18286,
      maskMove841)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), mark38, mark64, template275, [
       (EN.Certificate.SharedKeys.v16777, maskMove183), (EN.Certificate.SharedKeys.v18288,
       maskMove841)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), mark38, mark65, template276, [
       (EN.Certificate.SharedKeys.v16817, maskMove187), (EN.Certificate.SharedKeys.v18316,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), mark38, mark66, template276, [
       (EN.Certificate.SharedKeys.v16815, maskMove187), (EN.Certificate.SharedKeys.v18322,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), mark38, mark67, template276, [
       (EN.Certificate.SharedKeys.v16818, maskMove187), (EN.Certificate.SharedKeys.v18323,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 68), mark38, mark68, template276, [
       (EN.Certificate.SharedKeys.v16816, maskMove187), (EN.Certificate.SharedKeys.v18301,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), mark38, mark69, template276, [
       (EN.Certificate.SharedKeys.v16819, maskMove187), (EN.Certificate.SharedKeys.v18327,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 70), mark38, mark70, template276, [
       (EN.Certificate.SharedKeys.v16820, maskMove187), (EN.Certificate.SharedKeys.v18325,
       maskMove843)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), mark38, mark71, template277, [
       (EN.Certificate.SharedKeys.v18278, maskMove204), (EN.Certificate.SharedKeys.v19200,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), mark38, mark72, template277, [
       (EN.Certificate.SharedKeys.v18282, maskMove204), (EN.Certificate.SharedKeys.v19207,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), mark38, mark73, template277, [
       (EN.Certificate.SharedKeys.v18284, maskMove204), (EN.Certificate.SharedKeys.v19208,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), mark38, mark74, template277, [
       (EN.Certificate.SharedKeys.v18285, maskMove204), (EN.Certificate.SharedKeys.v19211,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), mark38, mark75, template277, [
       (EN.Certificate.SharedKeys.v18287, maskMove204), (EN.Certificate.SharedKeys.v19209,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), mark38, mark76, template277, [
       (EN.Certificate.SharedKeys.v18288, maskMove204), (EN.Certificate.SharedKeys.v19210,
       maskMove849)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), mark38, mark77, template278, [
       (EN.Certificate.SharedKeys.v18309, maskMove207), (EN.Certificate.SharedKeys.v19234,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 78), mark38, mark78, template278, [
       (EN.Certificate.SharedKeys.v18322, maskMove207), (EN.Certificate.SharedKeys.v19241,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 79), mark38, mark79, template278, [
       (EN.Certificate.SharedKeys.v18323, maskMove207), (EN.Certificate.SharedKeys.v19242,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 80), mark38, mark80, template278, [
       (EN.Certificate.SharedKeys.v18301, maskMove207), (EN.Certificate.SharedKeys.v19227,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 81), mark38, mark81, template278, [
       (EN.Certificate.SharedKeys.v18326, maskMove207), (EN.Certificate.SharedKeys.v19245,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 82), mark38, mark82, template278, [
       (EN.Certificate.SharedKeys.v18324, maskMove207), (EN.Certificate.SharedKeys.v19243,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 83), mark38, mark83, template278, [
       (EN.Certificate.SharedKeys.v18325, maskMove207), (EN.Certificate.SharedKeys.v19244,
       maskMove852)]⟩,
     ⟨(blockIndex 38), (blockIndex 84), mark38, mark84, template279, [
       (EN.Certificate.SharedKeys.v17112, maskMove238), (EN.Certificate.SharedKeys.v18716,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 85), mark38, mark85, template279, [
       (EN.Certificate.SharedKeys.v17111, maskMove238), (EN.Certificate.SharedKeys.v18715,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 86), mark38, mark86, template279, [
       (EN.Certificate.SharedKeys.v17113, maskMove238), (EN.Certificate.SharedKeys.v18717,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 87), mark38, mark87, template279, [
       (EN.Certificate.SharedKeys.v17115, maskMove238), (EN.Certificate.SharedKeys.v18720,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 88), mark38, mark88, template279, [
       (EN.Certificate.SharedKeys.v17114, maskMove238), (EN.Certificate.SharedKeys.v18718,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 89), mark38, mark89, template279, [
       (EN.Certificate.SharedKeys.v17116, maskMove238), (EN.Certificate.SharedKeys.v18722,
       maskMove883)]⟩,
     ⟨(blockIndex 38), (blockIndex 90), mark38, mark90, template280, [
       (EN.Certificate.SharedKeys.v17174, maskMove241), (EN.Certificate.SharedKeys.v18756,
       maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 91), mark38, mark91, template280, [
       (EN.Certificate.SharedKeys.v17173, maskMove241), (EN.Certificate.SharedKeys.v18763,
       maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 92), mark38, mark92, template280, [
       (EN.Certificate.SharedKeys.v17175, maskMove241), (EN.Certificate.SharedKeys.v18764,
       maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 93), mark38, mark93, template280, [
       (EN.Certificate.SharedKeys.v17167, maskMove241), (EN.Certificate.SharedKeys.v18739,
       maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 94), mark38, mark94, template280, [
       (EN.Certificate.SharedKeys.v17177, maskMove241), (EN.Certificate.SharedKeys.v18769,
       maskMove885)]⟩] (by checked_rfl)

end Representatives4576

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4608


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 95), mark38, mark95, template280, [
      (EN.Certificate.SharedKeys.v17176, maskMove241), (EN.Certificate.SharedKeys.v18765,
      maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 96), mark38, mark96, template280, [
       (EN.Certificate.SharedKeys.v17178, maskMove241), (EN.Certificate.SharedKeys.v18767,
       maskMove885)]⟩,
     ⟨(blockIndex 38), (blockIndex 97), mark38, mark97, template281, [
       (EN.Certificate.SharedKeys.v18710, maskMove250), (EN.Certificate.SharedKeys.v19728,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 98), mark38, mark98, template281, [
       (EN.Certificate.SharedKeys.v18715, maskMove250), (EN.Certificate.SharedKeys.v19736,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 99), mark38, mark99, template281, [
       (EN.Certificate.SharedKeys.v18717, maskMove250), (EN.Certificate.SharedKeys.v19737,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 100), mark38, mark100, template281, [
       (EN.Certificate.SharedKeys.v18719, maskMove250), (EN.Certificate.SharedKeys.v19741,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 101), mark38, mark101, template281, [
       (EN.Certificate.SharedKeys.v18721, maskMove250), (EN.Certificate.SharedKeys.v19739,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 102), mark38, mark102, template281, [
       (EN.Certificate.SharedKeys.v18718, maskMove250), (EN.Certificate.SharedKeys.v19738,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 103), mark38, mark103, template281, [
       (EN.Certificate.SharedKeys.v18722, maskMove250), (EN.Certificate.SharedKeys.v19740,
       maskMove893)]⟩,
     ⟨(blockIndex 38), (blockIndex 104), mark38, mark104, template282, [
       (EN.Certificate.SharedKeys.v18748, maskMove253), (EN.Certificate.SharedKeys.v19770,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 105), mark38, mark105, template282, [
       (EN.Certificate.SharedKeys.v18763, maskMove253), (EN.Certificate.SharedKeys.v19778,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 106), mark38, mark106, template282, [
       (EN.Certificate.SharedKeys.v18764, maskMove253), (EN.Certificate.SharedKeys.v19779,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 107), mark38, mark107, template282, [
       (EN.Certificate.SharedKeys.v18739, maskMove253), (EN.Certificate.SharedKeys.v19762,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 108), mark38, mark108, template282, [
       (EN.Certificate.SharedKeys.v18768, maskMove253), (EN.Certificate.SharedKeys.v19783,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 109), mark38, mark109, template282, [
       (EN.Certificate.SharedKeys.v18766, maskMove253), (EN.Certificate.SharedKeys.v19781,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 110), mark38, mark110, template282, [
       (EN.Certificate.SharedKeys.v18765, maskMove253), (EN.Certificate.SharedKeys.v19780,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 111), mark38, mark111, template282, [
       (EN.Certificate.SharedKeys.v18767, maskMove253), (EN.Certificate.SharedKeys.v19782,
       maskMove896)]⟩,
     ⟨(blockIndex 38), (blockIndex 112), mark38, mark112, template291, [
       (EN.Certificate.SharedKeys.v04080, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 113), mark38, mark113, template292, [
       (EN.Certificate.SharedKeys.v16780, maskMove330), (EN.Certificate.SharedKeys.v18284,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 114), mark38, mark114, template291, [
       (EN.Certificate.SharedKeys.v04099, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 115), mark38, mark115, template292, [
       (EN.Certificate.SharedKeys.v16784, maskMove330), (EN.Certificate.SharedKeys.v18289,
       maskMove982)]⟩,
     ⟨(blockIndex 38), (blockIndex 116), mark38, mark116, template291, [
       (EN.Certificate.SharedKeys.v04105, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), mark38, mark117, template292, [
       (EN.Certificate.SharedKeys.v16775, maskMove330), (EN.Certificate.SharedKeys.v18284,
       maskMove982)]⟩,
     ⟨(blockIndex 38), (blockIndex 118), mark38, mark118, template291, [
       (EN.Certificate.SharedKeys.v04110, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 119), mark38, mark119, template292, [
       (EN.Certificate.SharedKeys.v16785, maskMove330), (EN.Certificate.SharedKeys.v18291,
       maskMove982)]⟩,
     ⟨(blockIndex 38), (blockIndex 120), mark38, mark120, template292, [
       (EN.Certificate.SharedKeys.v16786, maskMove330), (EN.Certificate.SharedKeys.v18291,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), mark38, mark121, template293, [
       (EN.Certificate.SharedKeys.v16823, maskMove333), (EN.Certificate.SharedKeys.v18317,
       maskMove984)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), mark38, mark122, template293, [
       (EN.Certificate.SharedKeys.v16827, maskMove333), (EN.Certificate.SharedKeys.v18328,
       maskMove984)]⟩,
     ⟨(blockIndex 38), (blockIndex 123), mark38, mark123, template293, [
       (EN.Certificate.SharedKeys.v16818, maskMove333), (EN.Certificate.SharedKeys.v18323,
       maskMove984)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), mark38, mark124, template293, [
       (EN.Certificate.SharedKeys.v16818, maskMove334), (EN.Certificate.SharedKeys.v18302,
       maskMove984)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), mark38, mark125, template293, [
       (EN.Certificate.SharedKeys.v16828, maskMove333), (EN.Certificate.SharedKeys.v18332,
       maskMove984)]⟩,
     ⟨(blockIndex 38), (blockIndex 126), mark38, mark126, template293, [
       (EN.Certificate.SharedKeys.v16829, maskMove333), (EN.Certificate.SharedKeys.v18330,
       maskMove984)]⟩] (by checked_rfl)

end Representatives4608

namespace Representatives4640


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 127), mark38, mark127, template294, [
      (EN.Certificate.SharedKeys.v18279, maskMove342), (EN.Certificate.SharedKeys.v19201,
      maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), mark38, mark128, template294, [
       (EN.Certificate.SharedKeys.v18289, maskMove342), (EN.Certificate.SharedKeys.v19212,
       maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 129), mark38, mark129, template294, [
       (EN.Certificate.SharedKeys.v18284, maskMove342), (EN.Certificate.SharedKeys.v19208,
       maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), mark38, mark130, template294, [
       (EN.Certificate.SharedKeys.v18290, maskMove342), (EN.Certificate.SharedKeys.v19215,
       maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), mark38, mark131, template294, [
       (EN.Certificate.SharedKeys.v18290, maskMove343), (EN.Certificate.SharedKeys.v19213,
       maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 132), mark38, mark132, template294, [
       (EN.Certificate.SharedKeys.v18291, maskMove343), (EN.Certificate.SharedKeys.v19214,
       maskMove990)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), mark38, mark133, template295, [
       (EN.Certificate.SharedKeys.v18310, maskMove345), (EN.Certificate.SharedKeys.v19235,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), mark38, mark134, template295, [
       (EN.Certificate.SharedKeys.v18328, maskMove345), (EN.Certificate.SharedKeys.v19246,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 135), mark38, mark135, template295, [
       (EN.Certificate.SharedKeys.v18323, maskMove345), (EN.Certificate.SharedKeys.v19242,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), mark38, mark136, template295, [
       (EN.Certificate.SharedKeys.v18302, maskMove345), (EN.Certificate.SharedKeys.v19228,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 137), mark38, mark137, template295, [
       (EN.Certificate.SharedKeys.v18331, maskMove345), (EN.Certificate.SharedKeys.v19249,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 138), mark38, mark138, template295, [
       (EN.Certificate.SharedKeys.v18329, maskMove345), (EN.Certificate.SharedKeys.v19247,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), mark38, mark139, template295, [
       (EN.Certificate.SharedKeys.v18330, maskMove345), (EN.Certificate.SharedKeys.v19248,
       maskMove992)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), mark38, mark140, template296, [
       (EN.Certificate.SharedKeys.v17119, maskMove369), (EN.Certificate.SharedKeys.v18717,
       maskMove1011)]⟩,
     ⟨(blockIndex 38), (blockIndex 141), mark38, mark141, template296, [
       (EN.Certificate.SharedKeys.v17124, maskMove369), (EN.Certificate.SharedKeys.v18723,
       maskMove1012)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), mark38, mark142, template296, [
       (EN.Certificate.SharedKeys.v17113, maskMove369), (EN.Certificate.SharedKeys.v18717,
       maskMove1012)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), mark38, mark143, template296, [
       (EN.Certificate.SharedKeys.v17126, maskMove369), (EN.Certificate.SharedKeys.v18726,
       maskMove1012)]⟩,
     ⟨(blockIndex 38), (blockIndex 144), mark38, mark144, template296, [
       (EN.Certificate.SharedKeys.v17125, maskMove369), (EN.Certificate.SharedKeys.v18724,
       maskMove1012)]⟩,
     ⟨(blockIndex 38), (blockIndex 145), mark38, mark145, template296, [
       (EN.Certificate.SharedKeys.v17127, maskMove369), (EN.Certificate.SharedKeys.v18726,
       maskMove1011)]⟩,
     ⟨(blockIndex 38), (blockIndex 146), mark38, mark146, template297, [
       (EN.Certificate.SharedKeys.v17181, maskMove371), (EN.Certificate.SharedKeys.v18757,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 147), mark38, mark147, template297, [
       (EN.Certificate.SharedKeys.v17186, maskMove371), (EN.Certificate.SharedKeys.v18770,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), mark38, mark148, template297, [
       (EN.Certificate.SharedKeys.v17175, maskMove371), (EN.Certificate.SharedKeys.v18764,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), mark38, mark149, template297, [
       (EN.Certificate.SharedKeys.v17169, maskMove371), (EN.Certificate.SharedKeys.v18740,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), mark38, mark150, template297, [
       (EN.Certificate.SharedKeys.v17188, maskMove371), (EN.Certificate.SharedKeys.v18775,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 151), mark38, mark151, template297, [
       (EN.Certificate.SharedKeys.v17187, maskMove371), (EN.Certificate.SharedKeys.v18771,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 152), mark38, mark152, template297, [
       (EN.Certificate.SharedKeys.v17189, maskMove371), (EN.Certificate.SharedKeys.v18773,
       maskMove1014)]⟩,
     ⟨(blockIndex 38), (blockIndex 153), mark38, mark153, template298, [
       (EN.Certificate.SharedKeys.v18711, maskMove377), (EN.Certificate.SharedKeys.v19729,
       maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 154), mark38, mark154, template298, [
       (EN.Certificate.SharedKeys.v18723, maskMove377), (EN.Certificate.SharedKeys.v19742,
       maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 155), mark38, mark155, template298, [
       (EN.Certificate.SharedKeys.v18717, maskMove377), (EN.Certificate.SharedKeys.v19737,
       maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 156), mark38, mark156, template298, [
       (EN.Certificate.SharedKeys.v18725, maskMove377), (EN.Certificate.SharedKeys.v19746,
       maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 157), mark38, mark157, template298, [
       (EN.Certificate.SharedKeys.v18725, maskMove378), (EN.Certificate.SharedKeys.v19744,
       maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 158), mark38, mark158, template298, [
       (EN.Certificate.SharedKeys.v18724, maskMove377), (EN.Certificate.SharedKeys.v19743,
       maskMove1020)]⟩] (by checked_rfl)

end Representatives4640

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4672


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 159), mark38, mark159, template298, [
      (EN.Certificate.SharedKeys.v18726, maskMove378), (EN.Certificate.SharedKeys.v19745,
      maskMove1020)]⟩,
     ⟨(blockIndex 38), (blockIndex 160), mark38, mark160, template299, [
       (EN.Certificate.SharedKeys.v18749, maskMove380), (EN.Certificate.SharedKeys.v19771,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 161), mark38, mark161, template299, [
       (EN.Certificate.SharedKeys.v18770, maskMove380), (EN.Certificate.SharedKeys.v19784,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 162), mark38, mark162, template299, [
       (EN.Certificate.SharedKeys.v18764, maskMove380), (EN.Certificate.SharedKeys.v19779,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 163), mark38, mark163, template299, [
       (EN.Certificate.SharedKeys.v18740, maskMove380), (EN.Certificate.SharedKeys.v19763,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 164), mark38, mark164, template299, [
       (EN.Certificate.SharedKeys.v18774, maskMove380), (EN.Certificate.SharedKeys.v19788,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 165), mark38, mark165, template299, [
       (EN.Certificate.SharedKeys.v18772, maskMove380), (EN.Certificate.SharedKeys.v19786,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 166), mark38, mark166, template299, [
       (EN.Certificate.SharedKeys.v18771, maskMove380), (EN.Certificate.SharedKeys.v19785,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 167), mark38, mark167, template299, [
       (EN.Certificate.SharedKeys.v18773, maskMove380), (EN.Certificate.SharedKeys.v19787,
       maskMove1022)]⟩,
     ⟨(blockIndex 38), (blockIndex 168), mark38, mark168, template283, [
       (EN.Certificate.SharedKeys.v19897, maskMove476), (EN.Certificate.SharedKeys.v20213,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 169), mark38, mark169, template283, [
       (EN.Certificate.SharedKeys.v19895, maskMove476), (EN.Certificate.SharedKeys.v20218,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 170), mark38, mark170, template283, [
       (EN.Certificate.SharedKeys.v19896, maskMove476), (EN.Certificate.SharedKeys.v20219,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 171), mark38, mark171, template283, [
       (EN.Certificate.SharedKeys.v19898, maskMove476), (EN.Certificate.SharedKeys.v20224,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 172), mark38, mark172, template283, [
       (EN.Certificate.SharedKeys.v19899, maskMove476), (EN.Certificate.SharedKeys.v20221,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 173), mark38, mark173, template283, [
       (EN.Certificate.SharedKeys.v19900, maskMove476), (EN.Certificate.SharedKeys.v20222,
       maskMove1121)]⟩,
     ⟨(blockIndex 38), (blockIndex 174), mark38, mark174, template284, [
       (EN.Certificate.SharedKeys.v19911, maskMove479), (EN.Certificate.SharedKeys.v20252,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 175), mark38, mark175, template284, [
       (EN.Certificate.SharedKeys.v19915, maskMove479), (EN.Certificate.SharedKeys.v20257,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 176), mark38, mark176, template284, [
       (EN.Certificate.SharedKeys.v19916, maskMove479), (EN.Certificate.SharedKeys.v20258,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 177), mark38, mark177, template284, [
       (EN.Certificate.SharedKeys.v19906, maskMove479), (EN.Certificate.SharedKeys.v20239,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 178), mark38, mark178, template284, [
       (EN.Certificate.SharedKeys.v19919, maskMove479), (EN.Certificate.SharedKeys.v20263,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 179), mark38, mark179, template284, [
       (EN.Certificate.SharedKeys.v19917, maskMove479), (EN.Certificate.SharedKeys.v20260,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 180), mark38, mark180, template284, [
       (EN.Certificate.SharedKeys.v19918, maskMove479), (EN.Certificate.SharedKeys.v20261,
       maskMove1124)]⟩,
     ⟨(blockIndex 38), (blockIndex 181), mark38, mark181, template285, [
       (EN.Certificate.SharedKeys.v20207, maskMove491), (EN.Certificate.SharedKeys.v20658,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 182), mark38, mark182, template285, [
       (EN.Certificate.SharedKeys.v20218, maskMove491), (EN.Certificate.SharedKeys.v20664,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 183), mark38, mark183, template285, [
       (EN.Certificate.SharedKeys.v20219, maskMove491), (EN.Certificate.SharedKeys.v20665,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 184), mark38, mark184, template285, [
       (EN.Certificate.SharedKeys.v20223, maskMove491), (EN.Certificate.SharedKeys.v20668,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 185), mark38, mark185, template285, [
       (EN.Certificate.SharedKeys.v20220, maskMove491), (EN.Certificate.SharedKeys.v20661,
       maskMove1135)]⟩,
     ⟨(blockIndex 38), (blockIndex 186), mark38, mark186, template285, [
       (EN.Certificate.SharedKeys.v20221, maskMove491), (EN.Certificate.SharedKeys.v20666,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 187), mark38, mark187, template285, [
       (EN.Certificate.SharedKeys.v20222, maskMove491), (EN.Certificate.SharedKeys.v20667,
       maskMove1133)]⟩,
     ⟨(blockIndex 38), (blockIndex 188), mark38, mark188, template286, [
       (EN.Certificate.SharedKeys.v20246, maskMove494), (EN.Certificate.SharedKeys.v20677,
       maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 189), mark38, mark189, template286, [
       (EN.Certificate.SharedKeys.v20257, maskMove494), (EN.Certificate.SharedKeys.v20683,
       maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 190), mark38, mark190, template286, [
       (EN.Certificate.SharedKeys.v20258, maskMove494), (EN.Certificate.SharedKeys.v20684,
       maskMove1139)]⟩] (by checked_rfl)

end Representatives4672

namespace Representatives4704


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 191), mark38, mark191, template286, [
      (EN.Certificate.SharedKeys.v20239, maskMove494), (EN.Certificate.SharedKeys.v20673,
      maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 192), mark38, mark192, template286, [
       (EN.Certificate.SharedKeys.v20262, maskMove494), (EN.Certificate.SharedKeys.v20687,
       maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 193), mark38, mark193, template286, [
       (EN.Certificate.SharedKeys.v20259, maskMove494), (EN.Certificate.SharedKeys.v20680,
       maskMove1141)]⟩,
     ⟨(blockIndex 38), (blockIndex 194), mark38, mark194, template286, [
       (EN.Certificate.SharedKeys.v20260, maskMove494), (EN.Certificate.SharedKeys.v20685,
       maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 195), mark38, mark195, template286, [
       (EN.Certificate.SharedKeys.v20261, maskMove494), (EN.Certificate.SharedKeys.v20686,
       maskMove1139)]⟩,
     ⟨(blockIndex 38), (blockIndex 196), mark38, mark196, template287, [
       (EN.Certificate.SharedKeys.v19942, maskMove526), (EN.Certificate.SharedKeys.v20472,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 197), mark38, mark197, template287, [
       (EN.Certificate.SharedKeys.v19940, maskMove526), (EN.Certificate.SharedKeys.v20478,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 198), mark38, mark198, template287, [
       (EN.Certificate.SharedKeys.v19941, maskMove526), (EN.Certificate.SharedKeys.v20479,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 199), mark38, mark199, template287, [
       (EN.Certificate.SharedKeys.v19944, maskMove526), (EN.Certificate.SharedKeys.v20485,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 200), mark38, mark200, template287, [
       (EN.Certificate.SharedKeys.v19943, maskMove526), (EN.Certificate.SharedKeys.v20480,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 201), mark38, mark201, template287, [
       (EN.Certificate.SharedKeys.v19945, maskMove526), (EN.Certificate.SharedKeys.v20482,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 202), mark38, mark202, template287, [
       (EN.Certificate.SharedKeys.v19946, maskMove526), (EN.Certificate.SharedKeys.v20483,
       maskMove1201)]⟩,
     ⟨(blockIndex 38), (blockIndex 203), mark38, mark203, template288, [
       (EN.Certificate.SharedKeys.v19960, maskMove529), (EN.Certificate.SharedKeys.v20520,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 204), mark38, mark204, template288, [
       (EN.Certificate.SharedKeys.v19965, maskMove529), (EN.Certificate.SharedKeys.v20526,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 205), mark38, mark205, template288, [
       (EN.Certificate.SharedKeys.v19966, maskMove529), (EN.Certificate.SharedKeys.v20527,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 206), mark38, mark206, template288, [
       (EN.Certificate.SharedKeys.v19954, maskMove529), (EN.Certificate.SharedKeys.v20505,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 207), mark38, mark207, template288, [
       (EN.Certificate.SharedKeys.v19970, maskMove529), (EN.Certificate.SharedKeys.v20533,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 208), mark38, mark208, template288, [
       (EN.Certificate.SharedKeys.v19967, maskMove529), (EN.Certificate.SharedKeys.v20528,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 209), mark38, mark209, template288, [
       (EN.Certificate.SharedKeys.v19968, maskMove529), (EN.Certificate.SharedKeys.v20530,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 210), mark38, mark210, template288, [
       (EN.Certificate.SharedKeys.v19969, maskMove529), (EN.Certificate.SharedKeys.v20531,
       maskMove1204)]⟩,
     ⟨(blockIndex 38), (blockIndex 211), mark38, mark211, template289, [
       (EN.Certificate.SharedKeys.v20465, maskMove541), (EN.Certificate.SharedKeys.v20712,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 212), mark38, mark212, template289, [
       (EN.Certificate.SharedKeys.v20478, maskMove541), (EN.Certificate.SharedKeys.v20715,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 213), mark38, mark213, template289, [
       (EN.Certificate.SharedKeys.v20479, maskMove541), (EN.Certificate.SharedKeys.v20716,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 214), mark38, mark214, template289, [
       (EN.Certificate.SharedKeys.v20484, maskMove541), (EN.Certificate.SharedKeys.v20717,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 215), mark38, mark215, template289, [
       (EN.Certificate.SharedKeys.v20481, maskMove541), (EN.Certificate.SharedKeys.v20701,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 216), mark38, mark216, template289, [
       (EN.Certificate.SharedKeys.v20480, maskMove541), (EN.Certificate.SharedKeys.v20694,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 217), mark38, mark217, template289, [
       (EN.Certificate.SharedKeys.v20482, maskMove541), (EN.Certificate.SharedKeys.v20707,
       maskMove1217)]⟩,
     ⟨(blockIndex 38), (blockIndex 218), mark38, mark218, template289, [
       (EN.Certificate.SharedKeys.v20483, maskMove541), (EN.Certificate.SharedKeys.v20708,
       maskMove1218)]⟩,
     ⟨(blockIndex 38), (blockIndex 219), mark38, mark219, template290, [
       (EN.Certificate.SharedKeys.v20513, maskMove544), (EN.Certificate.SharedKeys.v20749,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 220), mark38, mark220, template290, [
       (EN.Certificate.SharedKeys.v20526, maskMove544), (EN.Certificate.SharedKeys.v20752,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 221), mark38, mark221, template290, [
       (EN.Certificate.SharedKeys.v20527, maskMove544), (EN.Certificate.SharedKeys.v20753,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 222), mark38, mark222, template290, [
       (EN.Certificate.SharedKeys.v20505, maskMove544), (EN.Certificate.SharedKeys.v20725,
       maskMove1222)]⟩] (by checked_rfl)

end Representatives4704

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4736


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 223), mark38, mark223, template290, [
      (EN.Certificate.SharedKeys.v20532, maskMove544), (EN.Certificate.SharedKeys.v20754,
      maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 224), mark38, mark224, template290, [
       (EN.Certificate.SharedKeys.v20529, maskMove544), (EN.Certificate.SharedKeys.v20738,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 225), mark38, mark225, template290, [
       (EN.Certificate.SharedKeys.v20528, maskMove544), (EN.Certificate.SharedKeys.v20731,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 226), mark38, mark226, template290, [
       (EN.Certificate.SharedKeys.v20530, maskMove544), (EN.Certificate.SharedKeys.v20744,
       maskMove1222)]⟩,
     ⟨(blockIndex 38), (blockIndex 227), mark38, mark227, template290, [
       (EN.Certificate.SharedKeys.v20531, maskMove544), (EN.Certificate.SharedKeys.v20745,
       maskMove1223)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), mark40, mark40, template271, [
       (EN.Certificate.SharedKeys.v16066, maskMove142), (EN.Certificate.SharedKeys.v16617,
       maskMove794)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), mark40, mark41, template271, [
       (EN.Certificate.SharedKeys.v16069, maskMove139), (EN.Certificate.SharedKeys.v16622,
       maskMove794)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), mark40, mark42, template271, [
       (EN.Certificate.SharedKeys.v16069, maskMove141), (EN.Certificate.SharedKeys.v16621,
       maskMove794)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), mark40, mark43, template272, [
       (EN.Certificate.SharedKeys.v16551, maskMove144), (EN.Certificate.SharedKeys.v17852,
       maskMove798)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), mark40, mark44, template272, [
       (EN.Certificate.SharedKeys.v16558, maskMove144), (EN.Certificate.SharedKeys.v17853,
       maskMove800)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), mark40, mark46, template272, [
       (EN.Certificate.SharedKeys.v16559, maskMove144), (EN.Certificate.SharedKeys.v17856,
       maskMove800)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), mark40, mark47, template272, [
       (EN.Certificate.SharedKeys.v16562, maskMove144), (EN.Certificate.SharedKeys.v17856,
       maskMove801)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), mark40, mark48, template272, [
       (EN.Certificate.SharedKeys.v16560, maskMove144), (EN.Certificate.SharedKeys.v17854,
       maskMove800)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), mark40, mark49, template273, [
       (EN.Certificate.SharedKeys.v16618, maskMove147), (EN.Certificate.SharedKeys.v17874,
       maskMove803)]⟩,
     ⟨(blockIndex 40), (blockIndex 50), mark40, mark50, template273, [
       (EN.Certificate.SharedKeys.v16625, maskMove147), (EN.Certificate.SharedKeys.v17875,
       maskMove804)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), mark40, mark52, template273, [
       (EN.Certificate.SharedKeys.v16618, maskMove148), (EN.Certificate.SharedKeys.v17868,
       maskMove804)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), mark40, mark53, template273, [
       (EN.Certificate.SharedKeys.v16626, maskMove147), (EN.Certificate.SharedKeys.v17880,
       maskMove804)]⟩,
     ⟨(blockIndex 40), (blockIndex 54), mark40, mark54, template273, [
       (EN.Certificate.SharedKeys.v16628, maskMove147), (EN.Certificate.SharedKeys.v17878,
       maskMove804)]⟩,
     ⟨(blockIndex 40), (blockIndex 55), mark40, mark55, template273, [
       (EN.Certificate.SharedKeys.v16626, maskMove148), (EN.Certificate.SharedKeys.v17876,
       maskMove804)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), mark40, mark56, template274, [
       (EN.Certificate.SharedKeys.v04075, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), mark40, mark57, template275, [
       (EN.Certificate.SharedKeys.v16779, maskMove183), (EN.Certificate.SharedKeys.v18278,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), mark40, mark58, template274, [
       (EN.Certificate.SharedKeys.v04081, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 59), mark40, mark59, template275, [
       (EN.Certificate.SharedKeys.v16774, maskMove184), (EN.Certificate.SharedKeys.v18278,
       maskMove841)]⟩,
     ⟨(blockIndex 40), (blockIndex 60), mark40, mark60, template274, [
       (EN.Certificate.SharedKeys.v04080, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), mark40, mark61, template275, [
       (EN.Certificate.SharedKeys.v16780, maskMove184), (EN.Certificate.SharedKeys.v18279,
       maskMove841)]⟩,
     ⟨(blockIndex 40), (blockIndex 62), mark40, mark62, template274, [
       (EN.Certificate.SharedKeys.v04093, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 63), mark40, mark63, template275, [
       (EN.Certificate.SharedKeys.v16782, maskMove184), (EN.Certificate.SharedKeys.v18281,
       maskMove841)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), mark40, mark64, template275, [
       (EN.Certificate.SharedKeys.v16783, maskMove184), (EN.Certificate.SharedKeys.v18281,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), mark40, mark65, template276, [
       (EN.Certificate.SharedKeys.v16822, maskMove187), (EN.Certificate.SharedKeys.v18308,
       maskMove843)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), mark40, mark66, template276, [
       (EN.Certificate.SharedKeys.v16817, maskMove189), (EN.Certificate.SharedKeys.v18309,
       maskMove843)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), mark40, mark67, template276, [
       (EN.Certificate.SharedKeys.v16823, maskMove189), (EN.Certificate.SharedKeys.v18310,
       maskMove843)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), mark40, mark68, template276, [
       (EN.Certificate.SharedKeys.v16817, maskMove190), (EN.Certificate.SharedKeys.v18299,
       maskMove843)]⟩] (by checked_rfl)

end Representatives4736

namespace Representatives4768


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 69), mark40, mark69, template276, [
      (EN.Certificate.SharedKeys.v16825, maskMove189), (EN.Certificate.SharedKeys.v18314,
      maskMove843)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), mark40, mark70, template276, [
       (EN.Certificate.SharedKeys.v16826, maskMove189), (EN.Certificate.SharedKeys.v18312,
       maskMove843)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), mark40, mark71, template277, [
       (EN.Certificate.SharedKeys.v18278, maskMove205), (EN.Certificate.SharedKeys.v19199,
       maskMove849)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), mark40, mark72, template277, [
       (EN.Certificate.SharedKeys.v18283, maskMove204), (EN.Certificate.SharedKeys.v19200,
       maskMove850)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), mark40, mark73, template277, [
       (EN.Certificate.SharedKeys.v18284, maskMove205), (EN.Certificate.SharedKeys.v19201,
       maskMove850)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), mark40, mark74, template277, [
       (EN.Certificate.SharedKeys.v18287, maskMove205), (EN.Certificate.SharedKeys.v19206,
       maskMove850)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), mark40, mark75, template277, [
       (EN.Certificate.SharedKeys.v18285, maskMove205), (EN.Certificate.SharedKeys.v19203,
       maskMove850)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), mark40, mark76, template277, [
       (EN.Certificate.SharedKeys.v18286, maskMove205), (EN.Certificate.SharedKeys.v19204,
       maskMove850)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), mark40, mark77, template278, [
       (EN.Certificate.SharedKeys.v18308, maskMove207), (EN.Certificate.SharedKeys.v19233,
       maskMove852)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), mark40, mark78, template278, [
       (EN.Certificate.SharedKeys.v18316, maskMove207), (EN.Certificate.SharedKeys.v19234,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), mark40, mark79, template278, [
       (EN.Certificate.SharedKeys.v18317, maskMove207), (EN.Certificate.SharedKeys.v19235,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), mark40, mark80, template278, [
       (EN.Certificate.SharedKeys.v18300, maskMove207), (EN.Certificate.SharedKeys.v19226,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), mark40, mark81, template278, [
       (EN.Certificate.SharedKeys.v18320, maskMove207), (EN.Certificate.SharedKeys.v19240,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), mark40, mark82, template278, [
       (EN.Certificate.SharedKeys.v18318, maskMove207), (EN.Certificate.SharedKeys.v19237,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), mark40, mark83, template278, [
       (EN.Certificate.SharedKeys.v18319, maskMove207), (EN.Certificate.SharedKeys.v19238,
       maskMove853)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), mark40, mark84, template279, [
       (EN.Certificate.SharedKeys.v17118, maskMove238), (EN.Certificate.SharedKeys.v18710,
       maskMove882)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), mark40, mark85, template279, [
       (EN.Certificate.SharedKeys.v17112, maskMove239), (EN.Certificate.SharedKeys.v18710,
       maskMove883)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), mark40, mark86, template279, [
       (EN.Certificate.SharedKeys.v17119, maskMove239), (EN.Certificate.SharedKeys.v18711,
       maskMove883)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), mark40, mark87, template279, [
       (EN.Certificate.SharedKeys.v17122, maskMove239), (EN.Certificate.SharedKeys.v18714,
       maskMove883)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), mark40, mark88, template279, [
       (EN.Certificate.SharedKeys.v17120, maskMove239), (EN.Certificate.SharedKeys.v18712,
       maskMove883)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), mark40, mark89, template279, [
       (EN.Certificate.SharedKeys.v17123, maskMove239), (EN.Certificate.SharedKeys.v18714,
       maskMove882)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), mark40, mark90, template280, [
       (EN.Certificate.SharedKeys.v17180, maskMove241), (EN.Certificate.SharedKeys.v18747,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 91), mark40, mark91, template280, [
       (EN.Certificate.SharedKeys.v17174, maskMove242), (EN.Certificate.SharedKeys.v18748,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 92), mark40, mark92, template280, [
       (EN.Certificate.SharedKeys.v17181, maskMove242), (EN.Certificate.SharedKeys.v18749,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), mark40, mark93, template280, [
       (EN.Certificate.SharedKeys.v17168, maskMove242), (EN.Certificate.SharedKeys.v18737,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 94), mark40, mark94, template280, [
       (EN.Certificate.SharedKeys.v17184, maskMove242), (EN.Certificate.SharedKeys.v18754,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 95), mark40, mark95, template280, [
       (EN.Certificate.SharedKeys.v17182, maskMove242), (EN.Certificate.SharedKeys.v18750,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 96), mark40, mark96, template280, [
       (EN.Certificate.SharedKeys.v17185, maskMove242), (EN.Certificate.SharedKeys.v18752,
       maskMove885)]⟩,
     ⟨(blockIndex 40), (blockIndex 97), mark40, mark97, template281, [
       (EN.Certificate.SharedKeys.v18710, maskMove251), (EN.Certificate.SharedKeys.v19727,
       maskMove893)]⟩,
     ⟨(blockIndex 40), (blockIndex 98), mark40, mark98, template281, [
       (EN.Certificate.SharedKeys.v18716, maskMove250), (EN.Certificate.SharedKeys.v19728,
       maskMove894)]⟩,
     ⟨(blockIndex 40), (blockIndex 99), mark40, mark99, template281, [
       (EN.Certificate.SharedKeys.v18717, maskMove251), (EN.Certificate.SharedKeys.v19729,
       maskMove894)]⟩,
     ⟨(blockIndex 40), (blockIndex 100), mark40, mark100, template281, [
       (EN.Certificate.SharedKeys.v18721, maskMove251), (EN.Certificate.SharedKeys.v19735,
       maskMove894)]⟩] (by checked_rfl)

end Representatives4768

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4800


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 101), mark40, mark101, template281, [
      (EN.Certificate.SharedKeys.v18719, maskMove251), (EN.Certificate.SharedKeys.v19732,
      maskMove894)]⟩,
     ⟨(blockIndex 40), (blockIndex 102), mark40, mark102, template281, [
       (EN.Certificate.SharedKeys.v18718, maskMove251), (EN.Certificate.SharedKeys.v19730,
       maskMove894)]⟩,
     ⟨(blockIndex 40), (blockIndex 103), mark40, mark103, template281, [
       (EN.Certificate.SharedKeys.v18720, maskMove251), (EN.Certificate.SharedKeys.v19733,
       maskMove894)]⟩,
     ⟨(blockIndex 40), (blockIndex 104), mark40, mark104, template282, [
       (EN.Certificate.SharedKeys.v18747, maskMove253), (EN.Certificate.SharedKeys.v19769,
       maskMove896)]⟩,
     ⟨(blockIndex 40), (blockIndex 105), mark40, mark105, template282, [
       (EN.Certificate.SharedKeys.v18756, maskMove253), (EN.Certificate.SharedKeys.v19770,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 106), mark40, mark106, template282, [
       (EN.Certificate.SharedKeys.v18757, maskMove253), (EN.Certificate.SharedKeys.v19771,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 107), mark40, mark107, template282, [
       (EN.Certificate.SharedKeys.v18738, maskMove253), (EN.Certificate.SharedKeys.v19761,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 108), mark40, mark108, template282, [
       (EN.Certificate.SharedKeys.v18761, maskMove253), (EN.Certificate.SharedKeys.v19777,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 109), mark40, mark109, template282, [
       (EN.Certificate.SharedKeys.v18759, maskMove253), (EN.Certificate.SharedKeys.v19774,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 110), mark40, mark110, template282, [
       (EN.Certificate.SharedKeys.v18758, maskMove253), (EN.Certificate.SharedKeys.v19772,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 111), mark40, mark111, template282, [
       (EN.Certificate.SharedKeys.v18760, maskMove253), (EN.Certificate.SharedKeys.v19775,
       maskMove897)]⟩,
     ⟨(blockIndex 40), (blockIndex 168), mark40, mark168, template283, [
       (EN.Certificate.SharedKeys.v19896, maskMove474), (EN.Certificate.SharedKeys.v20206,
       maskMove1121)]⟩,
     ⟨(blockIndex 40), (blockIndex 169), mark40, mark169, template283, [
       (EN.Certificate.SharedKeys.v19897, maskMove477), (EN.Certificate.SharedKeys.v20207,
       maskMove1121)]⟩,
     ⟨(blockIndex 40), (blockIndex 171), mark40, mark171, template283, [
       (EN.Certificate.SharedKeys.v19900, maskMove475), (EN.Certificate.SharedKeys.v20211,
       maskMove1121)]⟩,
     ⟨(blockIndex 40), (blockIndex 172), mark40, mark172, template283, [
       (EN.Certificate.SharedKeys.v19898, maskMove475), (EN.Certificate.SharedKeys.v20209,
       maskMove1121)]⟩,
     ⟨(blockIndex 40), (blockIndex 174), mark40, mark174, template284, [
       (EN.Certificate.SharedKeys.v19910, maskMove479), (EN.Certificate.SharedKeys.v20245,
       maskMove1124)]⟩,
     ⟨(blockIndex 40), (blockIndex 175), mark40, mark175, template284, [
       (EN.Certificate.SharedKeys.v19911, maskMove480), (EN.Certificate.SharedKeys.v20246,
       maskMove1124)]⟩,
     ⟨(blockIndex 40), (blockIndex 177), mark40, mark177, template284, [
       (EN.Certificate.SharedKeys.v19905, maskMove480), (EN.Certificate.SharedKeys.v20237,
       maskMove1124)]⟩,
     ⟨(blockIndex 40), (blockIndex 178), mark40, mark178, template284, [
       (EN.Certificate.SharedKeys.v19914, maskMove480), (EN.Certificate.SharedKeys.v20250,
       maskMove1124)]⟩,
     ⟨(blockIndex 40), (blockIndex 179), mark40, mark179, template284, [
       (EN.Certificate.SharedKeys.v19912, maskMove480), (EN.Certificate.SharedKeys.v20248,
       maskMove1124)]⟩,
     ⟨(blockIndex 40), (blockIndex 181), mark40, mark181, template285, [
       (EN.Certificate.SharedKeys.v20206, maskMove491), (EN.Certificate.SharedKeys.v20657,
       maskMove1133)]⟩,
     ⟨(blockIndex 40), (blockIndex 182), mark40, mark182, template285, [
       (EN.Certificate.SharedKeys.v20213, maskMove491), (EN.Certificate.SharedKeys.v20658,
       maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 184), mark40, mark184, template285, [
       (EN.Certificate.SharedKeys.v20216, maskMove491), (EN.Certificate.SharedKeys.v20663,
       maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 185), mark40, mark185, template285, [
       (EN.Certificate.SharedKeys.v20214, maskMove491), (EN.Certificate.SharedKeys.v20660,
       maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 186), mark40, mark186, template285, [
       (EN.Certificate.SharedKeys.v20215, maskMove491), (EN.Certificate.SharedKeys.v20661,
       maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 188), mark40, mark188, template286, [
       (EN.Certificate.SharedKeys.v20245, maskMove494), (EN.Certificate.SharedKeys.v20676,
       maskMove1139)]⟩,
     ⟨(blockIndex 40), (blockIndex 189), mark40, mark189, template286, [
       (EN.Certificate.SharedKeys.v20252, maskMove494), (EN.Certificate.SharedKeys.v20677,
       maskMove1140)]⟩,
     ⟨(blockIndex 40), (blockIndex 191), mark40, mark191, template286, [
       (EN.Certificate.SharedKeys.v20238, maskMove494), (EN.Certificate.SharedKeys.v20672,
       maskMove1140)]⟩,
     ⟨(blockIndex 40), (blockIndex 192), mark40, mark192, template286, [
       (EN.Certificate.SharedKeys.v20255, maskMove494), (EN.Certificate.SharedKeys.v20682,
       maskMove1140)]⟩,
     ⟨(blockIndex 40), (blockIndex 193), mark40, mark193, template286, [
       (EN.Certificate.SharedKeys.v20253, maskMove494), (EN.Certificate.SharedKeys.v20679,
       maskMove1140)]⟩,
     ⟨(blockIndex 40), (blockIndex 194), mark40, mark194, template286, [
       (EN.Certificate.SharedKeys.v20254, maskMove494), (EN.Certificate.SharedKeys.v20680,
       maskMove1140)]⟩,
     ⟨(blockIndex 40), (blockIndex 196), mark40, mark196, template287, [
       (EN.Certificate.SharedKeys.v19941, maskMove524), (EN.Certificate.SharedKeys.v20464,
       maskMove1201)]⟩] (by checked_rfl)

end Representatives4800

namespace Representatives4832


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 197), mark40, mark197, template287, [
      (EN.Certificate.SharedKeys.v19942, maskMove527), (EN.Certificate.SharedKeys.v20465,
      maskMove1201)]⟩,
     ⟨(blockIndex 40), (blockIndex 199), mark40, mark199, template287, [
       (EN.Certificate.SharedKeys.v19946, maskMove525), (EN.Certificate.SharedKeys.v20470,
       maskMove1201)]⟩,
     ⟨(blockIndex 40), (blockIndex 200), mark40, mark200, template287, [
       (EN.Certificate.SharedKeys.v19943, maskMove525), (EN.Certificate.SharedKeys.v20466,
       maskMove1201)]⟩,
     ⟨(blockIndex 40), (blockIndex 201), mark40, mark201, template287, [
       (EN.Certificate.SharedKeys.v19944, maskMove525), (EN.Certificate.SharedKeys.v20468,
       maskMove1201)]⟩,
     ⟨(blockIndex 40), (blockIndex 203), mark40, mark203, template288, [
       (EN.Certificate.SharedKeys.v19959, maskMove529), (EN.Certificate.SharedKeys.v20512,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 204), mark40, mark204, template288, [
       (EN.Certificate.SharedKeys.v19960, maskMove530), (EN.Certificate.SharedKeys.v20513,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 206), mark40, mark206, template288, [
       (EN.Certificate.SharedKeys.v19953, maskMove530), (EN.Certificate.SharedKeys.v20503,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 207), mark40, mark207, template288, [
       (EN.Certificate.SharedKeys.v19964, maskMove530), (EN.Certificate.SharedKeys.v20518,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 208), mark40, mark208, template288, [
       (EN.Certificate.SharedKeys.v19961, maskMove530), (EN.Certificate.SharedKeys.v20514,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 209), mark40, mark209, template288, [
       (EN.Certificate.SharedKeys.v19962, maskMove530), (EN.Certificate.SharedKeys.v20516,
       maskMove1204)]⟩,
     ⟨(blockIndex 40), (blockIndex 211), mark40, mark211, template289, [
       (EN.Certificate.SharedKeys.v20464, maskMove541), (EN.Certificate.SharedKeys.v20711,
       maskMove1217)]⟩,
     ⟨(blockIndex 40), (blockIndex 212), mark40, mark212, template289, [
       (EN.Certificate.SharedKeys.v20472, maskMove541), (EN.Certificate.SharedKeys.v20712,
       maskMove1219)]⟩,
     ⟨(blockIndex 40), (blockIndex 214), mark40, mark214, template289, [
       (EN.Certificate.SharedKeys.v20476, maskMove541), (EN.Certificate.SharedKeys.v20714,
       maskMove1219)]⟩,
     ⟨(blockIndex 40), (blockIndex 215), mark40, mark215, template289, [
       (EN.Certificate.SharedKeys.v20474, maskMove541), (EN.Certificate.SharedKeys.v20700,
       maskMove1217)]⟩,
     ⟨(blockIndex 40), (blockIndex 216), mark40, mark216, template289, [
       (EN.Certificate.SharedKeys.v20473, maskMove541), (EN.Certificate.SharedKeys.v20693,
       maskMove1219)]⟩,
     ⟨(blockIndex 40), (blockIndex 217), mark40, mark217, template289, [
       (EN.Certificate.SharedKeys.v20475, maskMove541), (EN.Certificate.SharedKeys.v20706,
       maskMove1219)]⟩,
     ⟨(blockIndex 40), (blockIndex 219), mark40, mark219, template290, [
       (EN.Certificate.SharedKeys.v20512, maskMove544), (EN.Certificate.SharedKeys.v20748,
       maskMove1222)]⟩,
     ⟨(blockIndex 40), (blockIndex 220), mark40, mark220, template290, [
       (EN.Certificate.SharedKeys.v20520, maskMove544), (EN.Certificate.SharedKeys.v20749,
       maskMove1224)]⟩,
     ⟨(blockIndex 40), (blockIndex 222), mark40, mark222, template290, [
       (EN.Certificate.SharedKeys.v20504, maskMove544), (EN.Certificate.SharedKeys.v20724,
       maskMove1224)]⟩,
     ⟨(blockIndex 40), (blockIndex 223), mark40, mark223, template290, [
       (EN.Certificate.SharedKeys.v20524, maskMove544), (EN.Certificate.SharedKeys.v20751,
       maskMove1224)]⟩,
     ⟨(blockIndex 40), (blockIndex 224), mark40, mark224, template290, [
       (EN.Certificate.SharedKeys.v20522, maskMove544), (EN.Certificate.SharedKeys.v20737,
       maskMove1222)]⟩,
     ⟨(blockIndex 40), (blockIndex 225), mark40, mark225, template290, [
       (EN.Certificate.SharedKeys.v20521, maskMove544), (EN.Certificate.SharedKeys.v20730,
       maskMove1224)]⟩,
     ⟨(blockIndex 40), (blockIndex 226), mark40, mark226, template290, [
       (EN.Certificate.SharedKeys.v20523, maskMove544), (EN.Certificate.SharedKeys.v20743,
       maskMove1224)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template271, [
       (EN.Certificate.SharedKeys.v16073, maskMove137), (EN.Certificate.SharedKeys.v16638,
       maskMove794)]⟩,
     ⟨(blockIndex 41), (blockIndex 42), mark41, mark42, template271, [
       (EN.Certificate.SharedKeys.v16074, maskMove138), (EN.Certificate.SharedKeys.v16636,
       maskMove795)]⟩,
     ⟨(blockIndex 41), (blockIndex 43), mark41, mark43, template272, [
       (EN.Certificate.SharedKeys.v16553, maskMove144), (EN.Certificate.SharedKeys.v17855,
       maskMove798)]⟩,
     ⟨(blockIndex 41), (blockIndex 44), mark41, mark44, template272, [
       (EN.Certificate.SharedKeys.v16565, maskMove144), (EN.Certificate.SharedKeys.v17860,
       maskMove798)]⟩,
     ⟨(blockIndex 41), (blockIndex 46), mark41, mark46, template272, [
       (EN.Certificate.SharedKeys.v16569, maskMove144), (EN.Certificate.SharedKeys.v17863,
       maskMove798)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), mark41, mark47, template272, [
       (EN.Certificate.SharedKeys.v16572, maskMove144), (EN.Certificate.SharedKeys.v17865,
       maskMove798)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), mark41, mark48, template272, [
       (EN.Certificate.SharedKeys.v16570, maskMove144), (EN.Certificate.SharedKeys.v17862,
       maskMove798)]⟩,
     ⟨(blockIndex 41), (blockIndex 49), mark41, mark49, template273, [
       (EN.Certificate.SharedKeys.v16620, maskMove147), (EN.Certificate.SharedKeys.v17879,
       maskMove803)]⟩,
     ⟨(blockIndex 41), (blockIndex 50), mark41, mark50, template273, [
       (EN.Certificate.SharedKeys.v16631, maskMove147), (EN.Certificate.SharedKeys.v17885,
       maskMove803)]⟩] (by checked_rfl)

end Representatives4832

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4864


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 52), mark41, mark52, template273, [
      (EN.Certificate.SharedKeys.v16621, maskMove148), (EN.Certificate.SharedKeys.v17872,
      maskMove803)]⟩,
     ⟨(blockIndex 41), (blockIndex 53), mark41, mark53, template273, [
       (EN.Certificate.SharedKeys.v16634, maskMove147), (EN.Certificate.SharedKeys.v17893,
       maskMove803)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), mark41, mark54, template273, [
       (EN.Certificate.SharedKeys.v16637, maskMove147), (EN.Certificate.SharedKeys.v17891,
       maskMove803)]⟩,
     ⟨(blockIndex 41), (blockIndex 55), mark41, mark55, template273, [
       (EN.Certificate.SharedKeys.v16635, maskMove147), (EN.Certificate.SharedKeys.v17888,
       maskMove803)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), mark41, mark56, template274, [
       (EN.Certificate.SharedKeys.v04087, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), mark41, mark57, template275, [
       (EN.Certificate.SharedKeys.v16781, maskMove183), (EN.Certificate.SharedKeys.v18288,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 58), mark41, mark58, template274, [
       (EN.Certificate.SharedKeys.v04111, maskMove20)]⟩,
     ⟨(blockIndex 41), (blockIndex 59), mark41, mark59, template275, [
       (EN.Certificate.SharedKeys.v16776, maskMove183), (EN.Certificate.SharedKeys.v18286,
       maskMove841)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), mark41, mark60, template274, [
       (EN.Certificate.SharedKeys.v04110, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), mark41, mark61, template275, [
       (EN.Certificate.SharedKeys.v16785, maskMove183), (EN.Certificate.SharedKeys.v18291,
       maskMove841)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), mark41, mark62, template274, [
       (EN.Certificate.SharedKeys.v04117, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 63), mark41, mark63, template275, [
       (EN.Certificate.SharedKeys.v16787, maskMove183), (EN.Certificate.SharedKeys.v18296,
       maskMove841)]⟩,
     ⟨(blockIndex 41), (blockIndex 64), mark41, mark64, template275, [
       (EN.Certificate.SharedKeys.v16789, maskMove183), (EN.Certificate.SharedKeys.v18297,
       maskMove841)]⟩,
     ⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template276, [
       (EN.Certificate.SharedKeys.v16824, maskMove187), (EN.Certificate.SharedKeys.v18321,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), mark41, mark66, template276, [
       (EN.Certificate.SharedKeys.v16819, maskMove187), (EN.Certificate.SharedKeys.v18327,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template276, [
       (EN.Certificate.SharedKeys.v16828, maskMove187), (EN.Certificate.SharedKeys.v18332,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), mark41, mark68, template276, [
       (EN.Certificate.SharedKeys.v16819, maskMove188), (EN.Certificate.SharedKeys.v18306,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template276, [
       (EN.Certificate.SharedKeys.v16830, maskMove187), (EN.Certificate.SharedKeys.v18342,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template276, [
       (EN.Certificate.SharedKeys.v16832, maskMove187), (EN.Certificate.SharedKeys.v18339,
       maskMove843)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), mark41, mark71, template277, [
       (EN.Certificate.SharedKeys.v18280, maskMove204), (EN.Certificate.SharedKeys.v19205,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template277, [
       (EN.Certificate.SharedKeys.v18285, maskMove204), (EN.Certificate.SharedKeys.v19211,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), mark41, mark73, template277, [
       (EN.Certificate.SharedKeys.v18290, maskMove204), (EN.Certificate.SharedKeys.v19215,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template277, [
       (EN.Certificate.SharedKeys.v18292, maskMove204), (EN.Certificate.SharedKeys.v19223,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), mark41, mark75, template277, [
       (EN.Certificate.SharedKeys.v18294, maskMove204), (EN.Certificate.SharedKeys.v19219,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), mark41, mark76, template277, [
       (EN.Certificate.SharedKeys.v18295, maskMove204), (EN.Certificate.SharedKeys.v19222,
       maskMove849)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template278, [
       (EN.Certificate.SharedKeys.v18313, maskMove207), (EN.Certificate.SharedKeys.v19239,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), mark41, mark78, template278, [
       (EN.Certificate.SharedKeys.v18326, maskMove207), (EN.Certificate.SharedKeys.v19245,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template278, [
       (EN.Certificate.SharedKeys.v18331, maskMove207), (EN.Certificate.SharedKeys.v19249,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), mark41, mark80, template278, [
       (EN.Certificate.SharedKeys.v18305, maskMove207), (EN.Certificate.SharedKeys.v19231,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template278, [
       (EN.Certificate.SharedKeys.v18340, maskMove207), (EN.Certificate.SharedKeys.v19257,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), mark41, mark82, template278, [
       (EN.Certificate.SharedKeys.v18335, maskMove207), (EN.Certificate.SharedKeys.v19253,
       maskMove852)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template278, [
       (EN.Certificate.SharedKeys.v18338, maskMove207), (EN.Certificate.SharedKeys.v19256,
       maskMove852)]⟩] (by checked_rfl)

end Representatives4864

namespace Representatives4896


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template279, [
      (EN.Certificate.SharedKeys.v17121, maskMove238), (EN.Certificate.SharedKeys.v18722,
      maskMove882)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template279, [
       (EN.Certificate.SharedKeys.v17115, maskMove238), (EN.Certificate.SharedKeys.v18720,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 86), mark41, mark86, template279, [
       (EN.Certificate.SharedKeys.v17126, maskMove238), (EN.Certificate.SharedKeys.v18726,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template279, [
       (EN.Certificate.SharedKeys.v17131, maskMove238), (EN.Certificate.SharedKeys.v18734,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template279, [
       (EN.Certificate.SharedKeys.v17129, maskMove238), (EN.Certificate.SharedKeys.v18729,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 89), mark41, mark89, template279, [
       (EN.Certificate.SharedKeys.v17133, maskMove238), (EN.Certificate.SharedKeys.v18735,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 90), mark41, mark90, template280, [
       (EN.Certificate.SharedKeys.v17183, maskMove241), (EN.Certificate.SharedKeys.v18762,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 91), mark41, mark91, template280, [
       (EN.Certificate.SharedKeys.v17177, maskMove241), (EN.Certificate.SharedKeys.v18769,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 92), mark41, mark92, template280, [
       (EN.Certificate.SharedKeys.v17188, maskMove241), (EN.Certificate.SharedKeys.v18775,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 93), mark41, mark93, template280, [
       (EN.Certificate.SharedKeys.v17171, maskMove241), (EN.Certificate.SharedKeys.v18745,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 94), mark41, mark94, template280, [
       (EN.Certificate.SharedKeys.v17193, maskMove241), (EN.Certificate.SharedKeys.v18790,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 95), mark41, mark95, template280, [
       (EN.Certificate.SharedKeys.v17191, maskMove241), (EN.Certificate.SharedKeys.v18780,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 96), mark41, mark96, template280, [
       (EN.Certificate.SharedKeys.v17195, maskMove241), (EN.Certificate.SharedKeys.v18787,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 97), mark41, mark97, template281, [
       (EN.Certificate.SharedKeys.v18713, maskMove250), (EN.Certificate.SharedKeys.v19734,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 98), mark41, mark98, template281, [
       (EN.Certificate.SharedKeys.v18719, maskMove250), (EN.Certificate.SharedKeys.v19741,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 99), mark41, mark99, template281, [
       (EN.Certificate.SharedKeys.v18725, maskMove250), (EN.Certificate.SharedKeys.v19746,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 100), mark41, mark100, template281, [
       (EN.Certificate.SharedKeys.v18730, maskMove250), (EN.Certificate.SharedKeys.v19758,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 101), mark41, mark101, template281, [
       (EN.Certificate.SharedKeys.v18732, maskMove250), (EN.Certificate.SharedKeys.v19754,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 102), mark41, mark102, template281, [
       (EN.Certificate.SharedKeys.v18728, maskMove250), (EN.Certificate.SharedKeys.v19750,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 103), mark41, mark103, template281, [
       (EN.Certificate.SharedKeys.v18733, maskMove250), (EN.Certificate.SharedKeys.v19757,
       maskMove893)]⟩,
     ⟨(blockIndex 41), (blockIndex 104), mark41, mark104, template282, [
       (EN.Certificate.SharedKeys.v18753, maskMove253), (EN.Certificate.SharedKeys.v19776,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 105), mark41, mark105, template282, [
       (EN.Certificate.SharedKeys.v18768, maskMove253), (EN.Certificate.SharedKeys.v19783,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 106), mark41, mark106, template282, [
       (EN.Certificate.SharedKeys.v18774, maskMove253), (EN.Certificate.SharedKeys.v19788,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 107), mark41, mark107, template282, [
       (EN.Certificate.SharedKeys.v18744, maskMove253), (EN.Certificate.SharedKeys.v19767,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 108), mark41, mark108, template282, [
       (EN.Certificate.SharedKeys.v18788, maskMove253), (EN.Certificate.SharedKeys.v19800,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 109), mark41, mark109, template282, [
       (EN.Certificate.SharedKeys.v18783, maskMove253), (EN.Certificate.SharedKeys.v19796,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 110), mark41, mark110, template282, [
       (EN.Certificate.SharedKeys.v18779, maskMove253), (EN.Certificate.SharedKeys.v19792,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 111), mark41, mark111, template282, [
       (EN.Certificate.SharedKeys.v18786, maskMove253), (EN.Certificate.SharedKeys.v19799,
       maskMove896)]⟩,
     ⟨(blockIndex 41), (blockIndex 168), mark41, mark168, template283, [
       (EN.Certificate.SharedKeys.v19899, maskMove474), (EN.Certificate.SharedKeys.v20217,
       maskMove1121)]⟩,
     ⟨(blockIndex 41), (blockIndex 169), mark41, mark169, template283, [
       (EN.Certificate.SharedKeys.v19898, maskMove476), (EN.Certificate.SharedKeys.v20224,
       maskMove1121)]⟩,
     ⟨(blockIndex 41), (blockIndex 171), mark41, mark171, template283, [
       (EN.Certificate.SharedKeys.v19901, maskMove476), (EN.Certificate.SharedKeys.v20235,
       maskMove1121)]⟩,
     ⟨(blockIndex 41), (blockIndex 172), mark41, mark172, template283, [
       (EN.Certificate.SharedKeys.v19903, maskMove476), (EN.Certificate.SharedKeys.v20232,
       maskMove1121)]⟩] (by checked_rfl)

end Representatives4896

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4928


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 174), mark41, mark174, template284, [
      (EN.Certificate.SharedKeys.v19913, maskMove479), (EN.Certificate.SharedKeys.v20256,
      maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 175), mark41, mark175, template284, [
       (EN.Certificate.SharedKeys.v19919, maskMove479), (EN.Certificate.SharedKeys.v20263,
       maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 177), mark41, mark177, template284, [
       (EN.Certificate.SharedKeys.v19908, maskMove479), (EN.Certificate.SharedKeys.v20243,
       maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 178), mark41, mark178, template284, [
       (EN.Certificate.SharedKeys.v19923, maskMove479), (EN.Certificate.SharedKeys.v20274,
       maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 179), mark41, mark179, template284, [
       (EN.Certificate.SharedKeys.v19922, maskMove479), (EN.Certificate.SharedKeys.v20271,
       maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 181), mark41, mark181, template285, [
       (EN.Certificate.SharedKeys.v20210, maskMove491), (EN.Certificate.SharedKeys.v20662,
       maskMove1133)]⟩,
     ⟨(blockIndex 41), (blockIndex 182), mark41, mark182, template285, [
       (EN.Certificate.SharedKeys.v20223, maskMove491), (EN.Certificate.SharedKeys.v20668,
       maskMove1133)]⟩,
     ⟨(blockIndex 41), (blockIndex 184), mark41, mark184, template285, [
       (EN.Certificate.SharedKeys.v20233, maskMove491), (EN.Certificate.SharedKeys.v20669,
       maskMove1133)]⟩,
     ⟨(blockIndex 41), (blockIndex 185), mark41, mark185, template285, [
       (EN.Certificate.SharedKeys.v20227, maskMove491), (EN.Certificate.SharedKeys.v20662,
       maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 186), mark41, mark186, template285, [
       (EN.Certificate.SharedKeys.v20231, maskMove491), (EN.Certificate.SharedKeys.v20668,
       maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 188), mark41, mark188, template286, [
       (EN.Certificate.SharedKeys.v20249, maskMove494), (EN.Certificate.SharedKeys.v20681,
       maskMove1139)]⟩,
     ⟨(blockIndex 41), (blockIndex 189), mark41, mark189, template286, [
       (EN.Certificate.SharedKeys.v20262, maskMove494), (EN.Certificate.SharedKeys.v20687,
       maskMove1139)]⟩,
     ⟨(blockIndex 41), (blockIndex 191), mark41, mark191, template286, [
       (EN.Certificate.SharedKeys.v20242, maskMove494), (EN.Certificate.SharedKeys.v20674,
       maskMove1139)]⟩,
     ⟨(blockIndex 41), (blockIndex 192), mark41, mark192, template286, [
       (EN.Certificate.SharedKeys.v20272, maskMove494), (EN.Certificate.SharedKeys.v20688,
       maskMove1139)]⟩,
     ⟨(blockIndex 41), (blockIndex 193), mark41, mark193, template286, [
       (EN.Certificate.SharedKeys.v20266, maskMove494), (EN.Certificate.SharedKeys.v20681,
       maskMove1141)]⟩,
     ⟨(blockIndex 41), (blockIndex 194), mark41, mark194, template286, [
       (EN.Certificate.SharedKeys.v20270, maskMove494), (EN.Certificate.SharedKeys.v20687,
       maskMove1141)]⟩,
     ⟨(blockIndex 41), (blockIndex 196), mark41, mark196, template287, [
       (EN.Certificate.SharedKeys.v19945, maskMove524), (EN.Certificate.SharedKeys.v20477,
       maskMove1201)]⟩,
     ⟨(blockIndex 41), (blockIndex 197), mark41, mark197, template287, [
       (EN.Certificate.SharedKeys.v19944, maskMove526), (EN.Certificate.SharedKeys.v20485,
       maskMove1201)]⟩,
     ⟨(blockIndex 41), (blockIndex 199), mark41, mark199, template287, [
       (EN.Certificate.SharedKeys.v19949, maskMove526), (EN.Certificate.SharedKeys.v20501,
       maskMove1201)]⟩,
     ⟨(blockIndex 41), (blockIndex 200), mark41, mark200, template287, [
       (EN.Certificate.SharedKeys.v19948, maskMove526), (EN.Certificate.SharedKeys.v20490,
       maskMove1201)]⟩,
     ⟨(blockIndex 41), (blockIndex 201), mark41, mark201, template287, [
       (EN.Certificate.SharedKeys.v19951, maskMove526), (EN.Certificate.SharedKeys.v20498,
       maskMove1201)]⟩,
     ⟨(blockIndex 41), (blockIndex 203), mark41, mark203, template288, [
       (EN.Certificate.SharedKeys.v19963, maskMove529), (EN.Certificate.SharedKeys.v20525,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 204), mark41, mark204, template288, [
       (EN.Certificate.SharedKeys.v19970, maskMove529), (EN.Certificate.SharedKeys.v20533,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 206), mark41, mark206, template288, [
       (EN.Certificate.SharedKeys.v19957, maskMove529), (EN.Certificate.SharedKeys.v20510,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 207), mark41, mark207, template288, [
       (EN.Certificate.SharedKeys.v19977, maskMove529), (EN.Certificate.SharedKeys.v20549,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 208), mark41, mark208, template288, [
       (EN.Certificate.SharedKeys.v19973, maskMove529), (EN.Certificate.SharedKeys.v20538,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 209), mark41, mark209, template288, [
       (EN.Certificate.SharedKeys.v19976, maskMove529), (EN.Certificate.SharedKeys.v20546,
       maskMove1204)]⟩,
     ⟨(blockIndex 41), (blockIndex 211), mark41, mark211, template289, [
       (EN.Certificate.SharedKeys.v20469, maskMove541), (EN.Certificate.SharedKeys.v20713,
       maskMove1217)]⟩,
     ⟨(blockIndex 41), (blockIndex 212), mark41, mark212, template289, [
       (EN.Certificate.SharedKeys.v20484, maskMove541), (EN.Certificate.SharedKeys.v20717,
       maskMove1217)]⟩,
     ⟨(blockIndex 41), (blockIndex 214), mark41, mark214, template289, [
       (EN.Certificate.SharedKeys.v20499, maskMove541), (EN.Certificate.SharedKeys.v20718,
       maskMove1217)]⟩,
     ⟨(blockIndex 41), (blockIndex 215), mark41, mark215, template289, [
       (EN.Certificate.SharedKeys.v20493, maskMove541), (EN.Certificate.SharedKeys.v20702,
       maskMove1217)]⟩,
     ⟨(blockIndex 41), (blockIndex 216), mark41, mark216, template289, [
       (EN.Certificate.SharedKeys.v20489, maskMove541), (EN.Certificate.SharedKeys.v20695,
       maskMove1217)]⟩] (by checked_rfl)

end Representatives4928

namespace Representatives4960


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 217), mark41, mark217, template289, [
      (EN.Certificate.SharedKeys.v20497, maskMove541), (EN.Certificate.SharedKeys.v20709,
      maskMove1217)]⟩,
     ⟨(blockIndex 41), (blockIndex 219), mark41, mark219, template290, [
       (EN.Certificate.SharedKeys.v20517, maskMove544), (EN.Certificate.SharedKeys.v20750,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 220), mark41, mark220, template290, [
       (EN.Certificate.SharedKeys.v20532, maskMove544), (EN.Certificate.SharedKeys.v20754,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 222), mark41, mark222, template290, [
       (EN.Certificate.SharedKeys.v20509, maskMove544), (EN.Certificate.SharedKeys.v20726,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 223), mark41, mark223, template290, [
       (EN.Certificate.SharedKeys.v20547, maskMove544), (EN.Certificate.SharedKeys.v20755,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 224), mark41, mark224, template290, [
       (EN.Certificate.SharedKeys.v20541, maskMove544), (EN.Certificate.SharedKeys.v20739,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 225), mark41, mark225, template290, [
       (EN.Certificate.SharedKeys.v20537, maskMove544), (EN.Certificate.SharedKeys.v20732,
       maskMove1222)]⟩,
     ⟨(blockIndex 41), (blockIndex 226), mark41, mark226, template290, [
       (EN.Certificate.SharedKeys.v20545, maskMove544), (EN.Certificate.SharedKeys.v20746,
       maskMove1222)]⟩,
     ⟨(blockIndex 42), (blockIndex 42), mark42, mark42, template271, [
       (EN.Certificate.SharedKeys.v16074, maskMove142), (EN.Certificate.SharedKeys.v16635,
       maskMove794)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), mark42, mark43, template272, [
       (EN.Certificate.SharedKeys.v16555, maskMove144), (EN.Certificate.SharedKeys.v17856,
       maskMove798)]⟩,
     ⟨(blockIndex 42), (blockIndex 44), mark42, mark44, template272, [
       (EN.Certificate.SharedKeys.v16567, maskMove144), (EN.Certificate.SharedKeys.v17860,
       maskMove800)]⟩,
     ⟨(blockIndex 42), (blockIndex 46), mark42, mark46, template272, [
       (EN.Certificate.SharedKeys.v16571, maskMove144), (EN.Certificate.SharedKeys.v17864,
       maskMove798)]⟩,
     ⟨(blockIndex 42), (blockIndex 47), mark42, mark47, template272, [
       (EN.Certificate.SharedKeys.v16577, maskMove144), (EN.Certificate.SharedKeys.v17866,
       maskMove800)]⟩,
     ⟨(blockIndex 42), (blockIndex 48), mark42, mark48, template272, [
       (EN.Certificate.SharedKeys.v16574, maskMove144), (EN.Certificate.SharedKeys.v17862,
       maskMove800)]⟩,
     ⟨(blockIndex 42), (blockIndex 49), mark42, mark49, template273, [
       (EN.Certificate.SharedKeys.v16622, maskMove147), (EN.Certificate.SharedKeys.v17880,
       maskMove803)]⟩,
     ⟨(blockIndex 42), (blockIndex 50), mark42, mark50, template273, [
       (EN.Certificate.SharedKeys.v16632, maskMove147), (EN.Certificate.SharedKeys.v17885,
       maskMove804)]⟩,
     ⟨(blockIndex 42), (blockIndex 52), mark42, mark52, template273, [
       (EN.Certificate.SharedKeys.v16622, maskMove148), (EN.Certificate.SharedKeys.v17872,
       maskMove804)]⟩,
     ⟨(blockIndex 42), (blockIndex 53), mark42, mark53, template273, [
       (EN.Certificate.SharedKeys.v16636, maskMove147), (EN.Certificate.SharedKeys.v17894,
       maskMove803)]⟩,
     ⟨(blockIndex 42), (blockIndex 54), mark42, mark54, template273, [
       (EN.Certificate.SharedKeys.v16639, maskMove147), (EN.Certificate.SharedKeys.v17892,
       maskMove803)]⟩,
     ⟨(blockIndex 42), (blockIndex 55), mark42, mark55, template273, [
       (EN.Certificate.SharedKeys.v16636, maskMove148), (EN.Certificate.SharedKeys.v17888,
       maskMove804)]⟩,
     ⟨(blockIndex 42), (blockIndex 56), mark42, mark56, template274, [
       (EN.Certificate.SharedKeys.v04093, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 57), mark42, mark57, template275, [
       (EN.Certificate.SharedKeys.v16782, maskMove183), (EN.Certificate.SharedKeys.v18287,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 58), mark42, mark58, template274, [
       (EN.Certificate.SharedKeys.v04111, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 59), mark42, mark59, template275, [
       (EN.Certificate.SharedKeys.v16776, maskMove184), (EN.Certificate.SharedKeys.v18285,
       maskMove841)]⟩,
     ⟨(blockIndex 42), (blockIndex 60), mark42, mark60, template274, [
       (EN.Certificate.SharedKeys.v04110, maskMove23)]⟩,
     ⟨(blockIndex 42), (blockIndex 61), mark42, mark61, template275, [
       (EN.Certificate.SharedKeys.v16785, maskMove184), (EN.Certificate.SharedKeys.v18290,
       maskMove841)]⟩,
     ⟨(blockIndex 42), (blockIndex 62), mark42, mark62, template274, [
       (EN.Certificate.SharedKeys.v04123, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 63), mark42, mark63, template275, [
       (EN.Certificate.SharedKeys.v16788, maskMove183), (EN.Certificate.SharedKeys.v18293,
       maskMove841)]⟩,
     ⟨(blockIndex 42), (blockIndex 64), mark42, mark64, template275, [
       (EN.Certificate.SharedKeys.v16789, maskMove184), (EN.Certificate.SharedKeys.v18295,
       maskMove841)]⟩,
     ⟨(blockIndex 42), (blockIndex 65), mark42, mark65, template276, [
       (EN.Certificate.SharedKeys.v16825, maskMove187), (EN.Certificate.SharedKeys.v18320,
       maskMove843)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), mark42, mark66, template276, [
       (EN.Certificate.SharedKeys.v16819, maskMove189), (EN.Certificate.SharedKeys.v18326,
       maskMove843)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), mark42, mark67, template276, [
       (EN.Certificate.SharedKeys.v16828, maskMove189), (EN.Certificate.SharedKeys.v18331,
       maskMove843)]⟩] (by checked_rfl)

end Representatives4960

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives4992


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 68), mark42, mark68, template276, [
      (EN.Certificate.SharedKeys.v16819, maskMove190), (EN.Certificate.SharedKeys.v18305,
      maskMove843)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), mark42, mark69, template276, [
       (EN.Certificate.SharedKeys.v16831, maskMove187), (EN.Certificate.SharedKeys.v18341,
       maskMove843)]⟩,
     ⟨(blockIndex 42), (blockIndex 70), mark42, mark70, template276, [
       (EN.Certificate.SharedKeys.v16832, maskMove189), (EN.Certificate.SharedKeys.v18338,
       maskMove843)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), mark42, mark71, template277, [
       (EN.Certificate.SharedKeys.v18281, maskMove204), (EN.Certificate.SharedKeys.v19206,
       maskMove849)]⟩,
     ⟨(blockIndex 42), (blockIndex 72), mark42, mark72, template277, [
       (EN.Certificate.SharedKeys.v18286, maskMove204), (EN.Certificate.SharedKeys.v19211,
       maskMove850)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), mark42, mark73, template277, [
       (EN.Certificate.SharedKeys.v18291, maskMove204), (EN.Certificate.SharedKeys.v19215,
       maskMove850)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), mark42, mark74, template277, [
       (EN.Certificate.SharedKeys.v18293, maskMove204), (EN.Certificate.SharedKeys.v19224,
       maskMove849)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), mark42, mark75, template277, [
       (EN.Certificate.SharedKeys.v18295, maskMove205), (EN.Certificate.SharedKeys.v19220,
       maskMove849)]⟩,
     ⟨(blockIndex 42), (blockIndex 76), mark42, mark76, template277, [
       (EN.Certificate.SharedKeys.v18297, maskMove204), (EN.Certificate.SharedKeys.v19222,
       maskMove850)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), mark42, mark77, template278, [
       (EN.Certificate.SharedKeys.v18314, maskMove207), (EN.Certificate.SharedKeys.v19240,
       maskMove852)]⟩,
     ⟨(blockIndex 42), (blockIndex 78), mark42, mark78, template278, [
       (EN.Certificate.SharedKeys.v18327, maskMove207), (EN.Certificate.SharedKeys.v19245,
       maskMove853)]⟩,
     ⟨(blockIndex 42), (blockIndex 79), mark42, mark79, template278, [
       (EN.Certificate.SharedKeys.v18332, maskMove207), (EN.Certificate.SharedKeys.v19249,
       maskMove853)]⟩,
     ⟨(blockIndex 42), (blockIndex 80), mark42, mark80, template278, [
       (EN.Certificate.SharedKeys.v18306, maskMove207), (EN.Certificate.SharedKeys.v19231,
       maskMove853)]⟩,
     ⟨(blockIndex 42), (blockIndex 81), mark42, mark81, template278, [
       (EN.Certificate.SharedKeys.v18341, maskMove207), (EN.Certificate.SharedKeys.v19258,
       maskMove852)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), mark42, mark82, template278, [
       (EN.Certificate.SharedKeys.v18336, maskMove207), (EN.Certificate.SharedKeys.v19254,
       maskMove852)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), mark42, mark83, template278, [
       (EN.Certificate.SharedKeys.v18339, maskMove207), (EN.Certificate.SharedKeys.v19256,
       maskMove853)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), mark42, mark84, template279, [
       (EN.Certificate.SharedKeys.v17122, maskMove238), (EN.Certificate.SharedKeys.v18721,
       maskMove882)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), mark42, mark85, template279, [
       (EN.Certificate.SharedKeys.v17115, maskMove239), (EN.Certificate.SharedKeys.v18719,
       maskMove883)]⟩,
     ⟨(blockIndex 42), (blockIndex 86), mark42, mark86, template279, [
       (EN.Certificate.SharedKeys.v17126, maskMove239), (EN.Certificate.SharedKeys.v18725,
       maskMove883)]⟩,
     ⟨(blockIndex 42), (blockIndex 87), mark42, mark87, template279, [
       (EN.Certificate.SharedKeys.v17132, maskMove238), (EN.Certificate.SharedKeys.v18731,
       maskMove883)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), mark42, mark88, template279, [
       (EN.Certificate.SharedKeys.v17129, maskMove239), (EN.Certificate.SharedKeys.v18728,
       maskMove883)]⟩,
     ⟨(blockIndex 42), (blockIndex 89), mark42, mark89, template279, [
       (EN.Certificate.SharedKeys.v17133, maskMove239), (EN.Certificate.SharedKeys.v18733,
       maskMove883)]⟩,
     ⟨(blockIndex 42), (blockIndex 90), mark42, mark90, template280, [
       (EN.Certificate.SharedKeys.v17184, maskMove241), (EN.Certificate.SharedKeys.v18761,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 91), mark42, mark91, template280, [
       (EN.Certificate.SharedKeys.v17177, maskMove242), (EN.Certificate.SharedKeys.v18768,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 92), mark42, mark92, template280, [
       (EN.Certificate.SharedKeys.v17188, maskMove242), (EN.Certificate.SharedKeys.v18774,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 93), mark42, mark93, template280, [
       (EN.Certificate.SharedKeys.v17171, maskMove242), (EN.Certificate.SharedKeys.v18744,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 94), mark42, mark94, template280, [
       (EN.Certificate.SharedKeys.v17194, maskMove241), (EN.Certificate.SharedKeys.v18789,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 95), mark42, mark95, template280, [
       (EN.Certificate.SharedKeys.v17191, maskMove242), (EN.Certificate.SharedKeys.v18779,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 96), mark42, mark96, template280, [
       (EN.Certificate.SharedKeys.v17195, maskMove242), (EN.Certificate.SharedKeys.v18786,
       maskMove885)]⟩,
     ⟨(blockIndex 42), (blockIndex 97), mark42, mark97, template281, [
       (EN.Certificate.SharedKeys.v18714, maskMove250), (EN.Certificate.SharedKeys.v19735,
       maskMove893)]⟩,
     ⟨(blockIndex 42), (blockIndex 98), mark42, mark98, template281, [
       (EN.Certificate.SharedKeys.v18720, maskMove250), (EN.Certificate.SharedKeys.v19741,
       maskMove894)]⟩,
     ⟨(blockIndex 42), (blockIndex 99), mark42, mark99, template281, [
       (EN.Certificate.SharedKeys.v18726, maskMove250), (EN.Certificate.SharedKeys.v19746,
       maskMove894)]⟩] (by checked_rfl)

end Representatives4992

namespace Representatives5024


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 100), mark42, mark100, template281, [
      (EN.Certificate.SharedKeys.v18731, maskMove250), (EN.Certificate.SharedKeys.v19759,
      maskMove893)]⟩,
     ⟨(blockIndex 42), (blockIndex 101), mark42, mark101, template281, [
       (EN.Certificate.SharedKeys.v18733, maskMove251), (EN.Certificate.SharedKeys.v19755,
       maskMove893)]⟩,
     ⟨(blockIndex 42), (blockIndex 102), mark42, mark102, template281, [
       (EN.Certificate.SharedKeys.v18729, maskMove250), (EN.Certificate.SharedKeys.v19750,
       maskMove894)]⟩,
     ⟨(blockIndex 42), (blockIndex 103), mark42, mark103, template281, [
       (EN.Certificate.SharedKeys.v18735, maskMove250), (EN.Certificate.SharedKeys.v19757,
       maskMove894)]⟩,
     ⟨(blockIndex 42), (blockIndex 104), mark42, mark104, template282, [
       (EN.Certificate.SharedKeys.v18754, maskMove253), (EN.Certificate.SharedKeys.v19777,
       maskMove896)]⟩,
     ⟨(blockIndex 42), (blockIndex 105), mark42, mark105, template282, [
       (EN.Certificate.SharedKeys.v18769, maskMove253), (EN.Certificate.SharedKeys.v19783,
       maskMove897)]⟩,
     ⟨(blockIndex 42), (blockIndex 106), mark42, mark106, template282, [
       (EN.Certificate.SharedKeys.v18775, maskMove253), (EN.Certificate.SharedKeys.v19788,
       maskMove897)]⟩,
     ⟨(blockIndex 42), (blockIndex 107), mark42, mark107, template282, [
       (EN.Certificate.SharedKeys.v18745, maskMove253), (EN.Certificate.SharedKeys.v19767,
       maskMove897)]⟩,
     ⟨(blockIndex 42), (blockIndex 108), mark42, mark108, template282, [
       (EN.Certificate.SharedKeys.v18789, maskMove253), (EN.Certificate.SharedKeys.v19801,
       maskMove896)]⟩,
     ⟨(blockIndex 42), (blockIndex 109), mark42, mark109, template282, [
       (EN.Certificate.SharedKeys.v18784, maskMove253), (EN.Certificate.SharedKeys.v19797,
       maskMove896)]⟩,
     ⟨(blockIndex 42), (blockIndex 110), mark42, mark110, template282, [
       (EN.Certificate.SharedKeys.v18780, maskMove253), (EN.Certificate.SharedKeys.v19792,
       maskMove897)]⟩,
     ⟨(blockIndex 42), (blockIndex 111), mark42, mark111, template282, [
       (EN.Certificate.SharedKeys.v18787, maskMove253), (EN.Certificate.SharedKeys.v19799,
       maskMove897)]⟩,
     ⟨(blockIndex 42), (blockIndex 168), mark42, mark168, template283, [
       (EN.Certificate.SharedKeys.v19900, maskMove474), (EN.Certificate.SharedKeys.v20216,
       maskMove1121)]⟩,
     ⟨(blockIndex 42), (blockIndex 169), mark42, mark169, template283, [
       (EN.Certificate.SharedKeys.v19898, maskMove477), (EN.Certificate.SharedKeys.v20223,
       maskMove1121)]⟩,
     ⟨(blockIndex 42), (blockIndex 171), mark42, mark171, template283, [
       (EN.Certificate.SharedKeys.v19902, maskMove476), (EN.Certificate.SharedKeys.v20234,
       maskMove1121)]⟩,
     ⟨(blockIndex 42), (blockIndex 172), mark42, mark172, template283, [
       (EN.Certificate.SharedKeys.v19903, maskMove477), (EN.Certificate.SharedKeys.v20231,
       maskMove1121)]⟩,
     ⟨(blockIndex 42), (blockIndex 174), mark42, mark174, template284, [
       (EN.Certificate.SharedKeys.v19914, maskMove479), (EN.Certificate.SharedKeys.v20255,
       maskMove1124)]⟩,
     ⟨(blockIndex 42), (blockIndex 175), mark42, mark175, template284, [
       (EN.Certificate.SharedKeys.v19919, maskMove480), (EN.Certificate.SharedKeys.v20262,
       maskMove1124)]⟩,
     ⟨(blockIndex 42), (blockIndex 177), mark42, mark177, template284, [
       (EN.Certificate.SharedKeys.v19908, maskMove480), (EN.Certificate.SharedKeys.v20242,
       maskMove1124)]⟩,
     ⟨(blockIndex 42), (blockIndex 178), mark42, mark178, template284, [
       (EN.Certificate.SharedKeys.v19924, maskMove479), (EN.Certificate.SharedKeys.v20273,
       maskMove1124)]⟩,
     ⟨(blockIndex 42), (blockIndex 179), mark42, mark179, template284, [
       (EN.Certificate.SharedKeys.v19922, maskMove480), (EN.Certificate.SharedKeys.v20270,
       maskMove1124)]⟩,
     ⟨(blockIndex 42), (blockIndex 181), mark42, mark181, template285, [
       (EN.Certificate.SharedKeys.v20211, maskMove491), (EN.Certificate.SharedKeys.v20663,
       maskMove1133)]⟩,
     ⟨(blockIndex 42), (blockIndex 182), mark42, mark182, template285, [
       (EN.Certificate.SharedKeys.v20224, maskMove491), (EN.Certificate.SharedKeys.v20668,
       maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 184), mark42, mark184, template285, [
       (EN.Certificate.SharedKeys.v20234, maskMove491), (EN.Certificate.SharedKeys.v20670,
       maskMove1133)]⟩,
     ⟨(blockIndex 42), (blockIndex 185), mark42, mark185, template285, [
       (EN.Certificate.SharedKeys.v20228, maskMove491), (EN.Certificate.SharedKeys.v20663,
       maskMove1135)]⟩,
     ⟨(blockIndex 42), (blockIndex 186), mark42, mark186, template285, [
       (EN.Certificate.SharedKeys.v20232, maskMove491), (EN.Certificate.SharedKeys.v20668,
       maskMove1136)]⟩,
     ⟨(blockIndex 42), (blockIndex 188), mark42, mark188, template286, [
       (EN.Certificate.SharedKeys.v20250, maskMove494), (EN.Certificate.SharedKeys.v20682,
       maskMove1139)]⟩,
     ⟨(blockIndex 42), (blockIndex 189), mark42, mark189, template286, [
       (EN.Certificate.SharedKeys.v20263, maskMove494), (EN.Certificate.SharedKeys.v20687,
       maskMove1140)]⟩,
     ⟨(blockIndex 42), (blockIndex 191), mark42, mark191, template286, [
       (EN.Certificate.SharedKeys.v20243, maskMove494), (EN.Certificate.SharedKeys.v20674,
       maskMove1140)]⟩,
     ⟨(blockIndex 42), (blockIndex 192), mark42, mark192, template286, [
       (EN.Certificate.SharedKeys.v20273, maskMove494), (EN.Certificate.SharedKeys.v20689,
       maskMove1139)]⟩,
     ⟨(blockIndex 42), (blockIndex 193), mark42, mark193, template286, [
       (EN.Certificate.SharedKeys.v20267, maskMove494), (EN.Certificate.SharedKeys.v20682,
       maskMove1141)]⟩,
     ⟨(blockIndex 42), (blockIndex 194), mark42, mark194, template286, [
       (EN.Certificate.SharedKeys.v20271, maskMove494), (EN.Certificate.SharedKeys.v20687,
       maskMove1142)]⟩] (by checked_rfl)

end Representatives5024

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5056


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 196), mark42, mark196, template287, [
      (EN.Certificate.SharedKeys.v19946, maskMove524), (EN.Certificate.SharedKeys.v20476,
      maskMove1201)]⟩,
     ⟨(blockIndex 42), (blockIndex 197), mark42, mark197, template287, [
       (EN.Certificate.SharedKeys.v19944, maskMove527), (EN.Certificate.SharedKeys.v20484,
       maskMove1201)]⟩,
     ⟨(blockIndex 42), (blockIndex 199), mark42, mark199, template287, [
       (EN.Certificate.SharedKeys.v19950, maskMove526), (EN.Certificate.SharedKeys.v20500,
       maskMove1201)]⟩,
     ⟨(blockIndex 42), (blockIndex 200), mark42, mark200, template287, [
       (EN.Certificate.SharedKeys.v19948, maskMove527), (EN.Certificate.SharedKeys.v20489,
       maskMove1201)]⟩,
     ⟨(blockIndex 42), (blockIndex 201), mark42, mark201, template287, [
       (EN.Certificate.SharedKeys.v19951, maskMove527), (EN.Certificate.SharedKeys.v20497,
       maskMove1201)]⟩,
     ⟨(blockIndex 42), (blockIndex 203), mark42, mark203, template288, [
       (EN.Certificate.SharedKeys.v19964, maskMove529), (EN.Certificate.SharedKeys.v20524,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 204), mark42, mark204, template288, [
       (EN.Certificate.SharedKeys.v19970, maskMove530), (EN.Certificate.SharedKeys.v20532,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 206), mark42, mark206, template288, [
       (EN.Certificate.SharedKeys.v19957, maskMove530), (EN.Certificate.SharedKeys.v20509,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 207), mark42, mark207, template288, [
       (EN.Certificate.SharedKeys.v19978, maskMove529), (EN.Certificate.SharedKeys.v20548,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 208), mark42, mark208, template288, [
       (EN.Certificate.SharedKeys.v19973, maskMove530), (EN.Certificate.SharedKeys.v20537,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 209), mark42, mark209, template288, [
       (EN.Certificate.SharedKeys.v19976, maskMove530), (EN.Certificate.SharedKeys.v20545,
       maskMove1204)]⟩,
     ⟨(blockIndex 42), (blockIndex 211), mark42, mark211, template289, [
       (EN.Certificate.SharedKeys.v20470, maskMove541), (EN.Certificate.SharedKeys.v20714,
       maskMove1217)]⟩,
     ⟨(blockIndex 42), (blockIndex 212), mark42, mark212, template289, [
       (EN.Certificate.SharedKeys.v20485, maskMove541), (EN.Certificate.SharedKeys.v20717,
       maskMove1219)]⟩,
     ⟨(blockIndex 42), (blockIndex 214), mark42, mark214, template289, [
       (EN.Certificate.SharedKeys.v20500, maskMove541), (EN.Certificate.SharedKeys.v20719,
       maskMove1217)]⟩,
     ⟨(blockIndex 42), (blockIndex 215), mark42, mark215, template289, [
       (EN.Certificate.SharedKeys.v20494, maskMove541), (EN.Certificate.SharedKeys.v20703,
       maskMove1217)]⟩,
     ⟨(blockIndex 42), (blockIndex 216), mark42, mark216, template289, [
       (EN.Certificate.SharedKeys.v20490, maskMove541), (EN.Certificate.SharedKeys.v20695,
       maskMove1219)]⟩,
     ⟨(blockIndex 42), (blockIndex 217), mark42, mark217, template289, [
       (EN.Certificate.SharedKeys.v20498, maskMove541), (EN.Certificate.SharedKeys.v20709,
       maskMove1219)]⟩,
     ⟨(blockIndex 42), (blockIndex 219), mark42, mark219, template290, [
       (EN.Certificate.SharedKeys.v20518, maskMove544), (EN.Certificate.SharedKeys.v20751,
       maskMove1222)]⟩,
     ⟨(blockIndex 42), (blockIndex 220), mark42, mark220, template290, [
       (EN.Certificate.SharedKeys.v20533, maskMove544), (EN.Certificate.SharedKeys.v20754,
       maskMove1224)]⟩,
     ⟨(blockIndex 42), (blockIndex 222), mark42, mark222, template290, [
       (EN.Certificate.SharedKeys.v20510, maskMove544), (EN.Certificate.SharedKeys.v20726,
       maskMove1224)]⟩,
     ⟨(blockIndex 42), (blockIndex 223), mark42, mark223, template290, [
       (EN.Certificate.SharedKeys.v20548, maskMove544), (EN.Certificate.SharedKeys.v20756,
       maskMove1222)]⟩,
     ⟨(blockIndex 42), (blockIndex 224), mark42, mark224, template290, [
       (EN.Certificate.SharedKeys.v20542, maskMove544), (EN.Certificate.SharedKeys.v20740,
       maskMove1222)]⟩,
     ⟨(blockIndex 42), (blockIndex 225), mark42, mark225, template290, [
       (EN.Certificate.SharedKeys.v20538, maskMove544), (EN.Certificate.SharedKeys.v20732,
       maskMove1224)]⟩,
     ⟨(blockIndex 42), (blockIndex 226), mark42, mark226, template290, [
       (EN.Certificate.SharedKeys.v20546, maskMove544), (EN.Certificate.SharedKeys.v20746,
       maskMove1224)]⟩,
     ⟨(blockIndex 43), (blockIndex 43), mark43, mark43, template300, [
       (EN.Certificate.SharedKeys.v17732, maskMove149), (EN.Certificate.SharedKeys.v21558,
       maskMove805)]⟩,
     ⟨(blockIndex 43), (blockIndex 44), mark43, mark44, template300, [
       (EN.Certificate.SharedKeys.v17733, maskMove149), (EN.Certificate.SharedKeys.v21559,
       maskMove805)]⟩,
     ⟨(blockIndex 43), (blockIndex 46), mark43, mark46, template300, [
       (EN.Certificate.SharedKeys.v17734, maskMove149), (EN.Certificate.SharedKeys.v21560,
       maskMove805)]⟩,
     ⟨(blockIndex 43), (blockIndex 47), mark43, mark47, template300, [
       (EN.Certificate.SharedKeys.v17735, maskMove150), (EN.Certificate.SharedKeys.v21560,
       maskMove808)]⟩,
     ⟨(blockIndex 43), (blockIndex 48), mark43, mark48, template300, [
       (EN.Certificate.SharedKeys.v17736, maskMove150), (EN.Certificate.SharedKeys.v21561,
       maskMove806)]⟩,
     ⟨(blockIndex 43), (blockIndex 49), mark43, mark49, template301, [
       (EN.Certificate.SharedKeys.v17786, maskMove151), (EN.Certificate.SharedKeys.v21572,
       maskMove810)]⟩,
     ⟨(blockIndex 43), (blockIndex 50), mark43, mark50, template301, [
       (EN.Certificate.SharedKeys.v17788, maskMove151), (EN.Certificate.SharedKeys.v21574,
       maskMove810)]⟩,
     ⟨(blockIndex 43), (blockIndex 52), mark43, mark52, template301, [
       (EN.Certificate.SharedKeys.v17787, maskMove151), (EN.Certificate.SharedKeys.v21573,
       maskMove810)]⟩] (by checked_rfl)

end Representatives5056

namespace Representatives5088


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
    [⟨(blockIndex 43), (blockIndex 53), mark43, mark53, template301, [
      (EN.Certificate.SharedKeys.v17789, maskMove151), (EN.Certificate.SharedKeys.v21576,
      maskMove810)]⟩,
     ⟨(blockIndex 43), (blockIndex 54), mark43, mark54, template301, [
       (EN.Certificate.SharedKeys.v17790, maskMove151), (EN.Certificate.SharedKeys.v21575,
       maskMove810)]⟩,
     ⟨(blockIndex 43), (blockIndex 55), mark43, mark55, template301, [
       (EN.Certificate.SharedKeys.v17792, maskMove151), (EN.Certificate.SharedKeys.v21577,
       maskMove810)]⟩,
     ⟨(blockIndex 43), (blockIndex 56), mark43, mark56, template302, [
       (EN.Certificate.SharedKeys.v04493, maskMove25)]⟩,
     ⟨(blockIndex 43), (blockIndex 57), mark43, mark57, template303, [
       (EN.Certificate.SharedKeys.v21627, maskMove191), (EN.Certificate.SharedKeys.v22145,
       maskMove844)]⟩,
     ⟨(blockIndex 43), (blockIndex 58), mark43, mark58, template302, [
       (EN.Certificate.SharedKeys.v04499, maskMove24)]⟩,
     ⟨(blockIndex 43), (blockIndex 59), mark43, mark59, template303, [
       (EN.Certificate.SharedKeys.v21622, maskMove191), (EN.Certificate.SharedKeys.v22146,
       maskMove844)]⟩,
     ⟨(blockIndex 43), (blockIndex 60), mark43, mark60, template302, [
       (EN.Certificate.SharedKeys.v04498, maskMove25)]⟩,
     ⟨(blockIndex 43), (blockIndex 61), mark43, mark61, template303, [
       (EN.Certificate.SharedKeys.v21628, maskMove191), (EN.Certificate.SharedKeys.v22147,
       maskMove844)]⟩,
     ⟨(blockIndex 43), (blockIndex 62), mark43, mark62, template302, [
       (EN.Certificate.SharedKeys.v04504, maskMove25)]⟩,
     ⟨(blockIndex 43), (blockIndex 63), mark43, mark63, template303, [
       (EN.Certificate.SharedKeys.v21630, maskMove191), (EN.Certificate.SharedKeys.v22152,
       maskMove844)]⟩,
     ⟨(blockIndex 43), (blockIndex 64), mark43, mark64, template303, [
       (EN.Certificate.SharedKeys.v21629, maskMove191), (EN.Certificate.SharedKeys.v22149,
       maskMove844)]⟩,
     ⟨(blockIndex 43), (blockIndex 65), mark43, mark65, template304, [
       (EN.Certificate.SharedKeys.v21692, maskMove195), (EN.Certificate.SharedKeys.v22190,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 66), mark43, mark66, template304, [
       (EN.Certificate.SharedKeys.v21686, maskMove195), (EN.Certificate.SharedKeys.v22191,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 67), mark43, mark67, template304, [
       (EN.Certificate.SharedKeys.v21693, maskMove195), (EN.Certificate.SharedKeys.v22192,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 68), mark43, mark68, template304, [
       (EN.Certificate.SharedKeys.v21686, maskMove196), (EN.Certificate.SharedKeys.v22182,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 69), mark43, mark69, template304, [
       (EN.Certificate.SharedKeys.v21695, maskMove195), (EN.Certificate.SharedKeys.v22197,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 70), mark43, mark70, template304, [
       (EN.Certificate.SharedKeys.v21694, maskMove195), (EN.Certificate.SharedKeys.v22194,
       maskMove846)]⟩,
     ⟨(blockIndex 43), (blockIndex 71), mark43, mark71, template305, [
       (EN.Certificate.SharedKeys.v22079, maskMove208), (EN.Certificate.SharedKeys.v22709,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 72), mark43, mark72, template305, [
       (EN.Certificate.SharedKeys.v22080, maskMove208), (EN.Certificate.SharedKeys.v22710,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 73), mark43, mark73, template305, [
       (EN.Certificate.SharedKeys.v22081, maskMove208), (EN.Certificate.SharedKeys.v22711,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 74), mark43, mark74, template305, [
       (EN.Certificate.SharedKeys.v22084, maskMove208), (EN.Certificate.SharedKeys.v22716,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 75), mark43, mark75, template305, [
       (EN.Certificate.SharedKeys.v22082, maskMove208), (EN.Certificate.SharedKeys.v22712,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 76), mark43, mark76, template305, [
       (EN.Certificate.SharedKeys.v22083, maskMove208), (EN.Certificate.SharedKeys.v22714,
       maskMove854)]⟩,
     ⟨(blockIndex 43), (blockIndex 77), mark43, mark77, template306, [
       (EN.Certificate.SharedKeys.v22116, maskMove211), (EN.Certificate.SharedKeys.v22764,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 78), mark43, mark78, template306, [
       (EN.Certificate.SharedKeys.v22117, maskMove211), (EN.Certificate.SharedKeys.v22765,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 79), mark43, mark79, template306, [
       (EN.Certificate.SharedKeys.v22118, maskMove211), (EN.Certificate.SharedKeys.v22766,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 80), mark43, mark80, template306, [
       (EN.Certificate.SharedKeys.v22109, maskMove211), (EN.Certificate.SharedKeys.v22755,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 81), mark43, mark81, template306, [
       (EN.Certificate.SharedKeys.v22121, maskMove211), (EN.Certificate.SharedKeys.v22771,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 82), mark43, mark82, template306, [
       (EN.Certificate.SharedKeys.v22119, maskMove211), (EN.Certificate.SharedKeys.v22767,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 83), mark43, mark83, template306, [
       (EN.Certificate.SharedKeys.v22120, maskMove211), (EN.Certificate.SharedKeys.v22769,
       maskMove857)]⟩,
     ⟨(blockIndex 43), (blockIndex 84), mark43, mark84, template307, [
       (EN.Certificate.SharedKeys.v22145, maskMove243), (EN.Certificate.SharedKeys.v22885,
       maskMove886)]⟩] (by checked_rfl)

end Representatives5088

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5120


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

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
    [⟨(blockIndex 43), (blockIndex 85), mark43, mark85, template307, [
      (EN.Certificate.SharedKeys.v22146, maskMove243), (EN.Certificate.SharedKeys.v22886,
      maskMove886)]⟩,
     ⟨(blockIndex 43), (blockIndex 86), mark43, mark86, template307, [
       (EN.Certificate.SharedKeys.v22147, maskMove243), (EN.Certificate.SharedKeys.v22887,
       maskMove886)]⟩,
     ⟨(blockIndex 43), (blockIndex 87), mark43, mark87, template307, [
       (EN.Certificate.SharedKeys.v22150, maskMove243), (EN.Certificate.SharedKeys.v22891,
       maskMove886)]⟩,
     ⟨(blockIndex 43), (blockIndex 88), mark43, mark88, template307, [
       (EN.Certificate.SharedKeys.v22148, maskMove243), (EN.Certificate.SharedKeys.v22888,
       maskMove886)]⟩,
     ⟨(blockIndex 43), (blockIndex 89), mark43, mark89, template307, [
       (EN.Certificate.SharedKeys.v22149, maskMove243), (EN.Certificate.SharedKeys.v22889,
       maskMove886)]⟩,
     ⟨(blockIndex 43), (blockIndex 90), mark43, mark90, template308, [
       (EN.Certificate.SharedKeys.v22190, maskMove246), (EN.Certificate.SharedKeys.v22924,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 91), mark43, mark91, template308, [
       (EN.Certificate.SharedKeys.v22191, maskMove246), (EN.Certificate.SharedKeys.v22925,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 92), mark43, mark92, template308, [
       (EN.Certificate.SharedKeys.v22192, maskMove246), (EN.Certificate.SharedKeys.v22926,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 93), mark43, mark93, template308, [
       (EN.Certificate.SharedKeys.v22182, maskMove246), (EN.Certificate.SharedKeys.v22917,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 94), mark43, mark94, template308, [
       (EN.Certificate.SharedKeys.v22195, maskMove246), (EN.Certificate.SharedKeys.v22930,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 95), mark43, mark95, template308, [
       (EN.Certificate.SharedKeys.v22193, maskMove246), (EN.Certificate.SharedKeys.v22927,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 96), mark43, mark96, template308, [
       (EN.Certificate.SharedKeys.v22194, maskMove246), (EN.Certificate.SharedKeys.v22928,
       maskMove889)]⟩,
     ⟨(blockIndex 43), (blockIndex 97), mark43, mark97, template309, [
       (EN.Certificate.SharedKeys.v22709, maskMove254), (EN.Certificate.SharedKeys.v23241,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 98), mark43, mark98, template309, [
       (EN.Certificate.SharedKeys.v22710, maskMove254), (EN.Certificate.SharedKeys.v23242,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 99), mark43, mark99, template309, [
       (EN.Certificate.SharedKeys.v22711, maskMove254), (EN.Certificate.SharedKeys.v23243,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 100), mark43, mark100, template309, [
       (EN.Certificate.SharedKeys.v22715, maskMove254), (EN.Certificate.SharedKeys.v23247,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 101), mark43, mark101, template309, [
       (EN.Certificate.SharedKeys.v22712, maskMove254), (EN.Certificate.SharedKeys.v23244,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 102), mark43, mark102, template309, [
       (EN.Certificate.SharedKeys.v22713, maskMove254), (EN.Certificate.SharedKeys.v23245,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 103), mark43, mark103, template309, [
       (EN.Certificate.SharedKeys.v22714, maskMove254), (EN.Certificate.SharedKeys.v23246,
       maskMove898)]⟩,
     ⟨(blockIndex 43), (blockIndex 104), mark43, mark104, template310, [
       (EN.Certificate.SharedKeys.v22764, maskMove256), (EN.Certificate.SharedKeys.v23289,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 105), mark43, mark105, template310, [
       (EN.Certificate.SharedKeys.v22765, maskMove256), (EN.Certificate.SharedKeys.v23290,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 106), mark43, mark106, template310, [
       (EN.Certificate.SharedKeys.v22766, maskMove256), (EN.Certificate.SharedKeys.v23291,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 107), mark43, mark107, template310, [
       (EN.Certificate.SharedKeys.v22755, maskMove256), (EN.Certificate.SharedKeys.v23281,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 108), mark43, mark108, template310, [
       (EN.Certificate.SharedKeys.v22770, maskMove256), (EN.Certificate.SharedKeys.v23295,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 109), mark43, mark109, template310, [
       (EN.Certificate.SharedKeys.v22767, maskMove256), (EN.Certificate.SharedKeys.v23292,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 110), mark43, mark110, template310, [
       (EN.Certificate.SharedKeys.v22768, maskMove256), (EN.Certificate.SharedKeys.v23293,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 111), mark43, mark111, template310, [
       (EN.Certificate.SharedKeys.v22769, maskMove256), (EN.Certificate.SharedKeys.v23294,
       maskMove902)]⟩,
     ⟨(blockIndex 43), (blockIndex 168), mark43, mark168, template311, [
       (EN.Certificate.SharedKeys.v23482, maskMove481), (EN.Certificate.SharedKeys.v23648,
       maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 169), mark43, mark169, template311, [
       (EN.Certificate.SharedKeys.v23483, maskMove481), (EN.Certificate.SharedKeys.v23649,
       maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 171), mark43, mark171, template311, [
       (EN.Certificate.SharedKeys.v23485, maskMove481), (EN.Certificate.SharedKeys.v23654,
       maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 172), mark43, mark172, template311, [
       (EN.Certificate.SharedKeys.v23484, maskMove481), (EN.Certificate.SharedKeys.v23651,
       maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 174), mark43, mark174, template312, [
       (EN.Certificate.SharedKeys.v23507, maskMove485), (EN.Certificate.SharedKeys.v23671,
       maskMove1128)]⟩] (by checked_rfl)

end Representatives5120

namespace Representatives5152


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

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
    [⟨(blockIndex 43), (blockIndex 175), mark43, mark175, template312, [
      (EN.Certificate.SharedKeys.v23508, maskMove485), (EN.Certificate.SharedKeys.v23672,
      maskMove1128)]⟩,
     ⟨(blockIndex 43), (blockIndex 177), mark43, mark177, template312, [
       (EN.Certificate.SharedKeys.v23502, maskMove485), (EN.Certificate.SharedKeys.v23667,
       maskMove1128)]⟩,
     ⟨(blockIndex 43), (blockIndex 178), mark43, mark178, template312, [
       (EN.Certificate.SharedKeys.v23510, maskMove485), (EN.Certificate.SharedKeys.v23677,
       maskMove1128)]⟩,
     ⟨(blockIndex 43), (blockIndex 179), mark43, mark179, template312, [
       (EN.Certificate.SharedKeys.v23509, maskMove485), (EN.Certificate.SharedKeys.v23674,
       maskMove1128)]⟩,
     ⟨(blockIndex 43), (blockIndex 181), mark43, mark181, template313, [
       (EN.Certificate.SharedKeys.v23611, maskMove495), (EN.Certificate.SharedKeys.v23712,
       maskMove1143)]⟩,
     ⟨(blockIndex 43), (blockIndex 182), mark43, mark182, template313, [
       (EN.Certificate.SharedKeys.v23612, maskMove495), (EN.Certificate.SharedKeys.v23713,
       maskMove1143)]⟩,
     ⟨(blockIndex 43), (blockIndex 184), mark43, mark184, template313, [
       (EN.Certificate.SharedKeys.v23615, maskMove495), (EN.Certificate.SharedKeys.v23715,
       maskMove1143)]⟩,
     ⟨(blockIndex 43), (blockIndex 185), mark43, mark185, template313, [
       (EN.Certificate.SharedKeys.v23613, maskMove495), (EN.Certificate.SharedKeys.v23692,
       maskMove1143)]⟩,
     ⟨(blockIndex 43), (blockIndex 186), mark43, mark186, template313, [
       (EN.Certificate.SharedKeys.v23614, maskMove495), (EN.Certificate.SharedKeys.v23706,
       maskMove1143)]⟩,
     ⟨(blockIndex 43), (blockIndex 188), mark43, mark188, template314, [
       (EN.Certificate.SharedKeys.v23632, maskMove500), (EN.Certificate.SharedKeys.v23760,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 189), mark43, mark189, template314, [
       (EN.Certificate.SharedKeys.v23633, maskMove500), (EN.Certificate.SharedKeys.v23761,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 191), mark43, mark191, template314, [
       (EN.Certificate.SharedKeys.v23628, maskMove500), (EN.Certificate.SharedKeys.v23732,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 192), mark43, mark192, template314, [
       (EN.Certificate.SharedKeys.v23636, maskMove500), (EN.Certificate.SharedKeys.v23763,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 193), mark43, mark193, template314, [
       (EN.Certificate.SharedKeys.v23634, maskMove500), (EN.Certificate.SharedKeys.v23740,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 194), mark43, mark194, template314, [
       (EN.Certificate.SharedKeys.v23635, maskMove500), (EN.Certificate.SharedKeys.v23754,
       maskMove1149)]⟩,
     ⟨(blockIndex 43), (blockIndex 196), mark43, mark196, template315, [
       (EN.Certificate.SharedKeys.v23648, maskMove531), (EN.Certificate.SharedKeys.v23791,
       maskMove1205)]⟩,
     ⟨(blockIndex 43), (blockIndex 197), mark43, mark197, template315, [
       (EN.Certificate.SharedKeys.v23649, maskMove531), (EN.Certificate.SharedKeys.v23792,
       maskMove1205)]⟩,
     ⟨(blockIndex 43), (blockIndex 199), mark43, mark199, template315, [
       (EN.Certificate.SharedKeys.v23652, maskMove531), (EN.Certificate.SharedKeys.v23793,
       maskMove1205)]⟩,
     ⟨(blockIndex 43), (blockIndex 200), mark43, mark200, template315, [
       (EN.Certificate.SharedKeys.v23650, maskMove531), (EN.Certificate.SharedKeys.v23779,
       maskMove1205)]⟩,
     ⟨(blockIndex 43), (blockIndex 201), mark43, mark201, template315, [
       (EN.Certificate.SharedKeys.v23651, maskMove531), (EN.Certificate.SharedKeys.v23786,
       maskMove1205)]⟩,
     ⟨(blockIndex 43), (blockIndex 203), mark43, mark203, template316, [
       (EN.Certificate.SharedKeys.v23671, maskMove535), (EN.Certificate.SharedKeys.v23825,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 204), mark43, mark204, template316, [
       (EN.Certificate.SharedKeys.v23672, maskMove535), (EN.Certificate.SharedKeys.v23826,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 206), mark43, mark206, template316, [
       (EN.Certificate.SharedKeys.v23667, maskMove535), (EN.Certificate.SharedKeys.v23806,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 207), mark43, mark207, template316, [
       (EN.Certificate.SharedKeys.v23675, maskMove535), (EN.Certificate.SharedKeys.v23827,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 208), mark43, mark208, template316, [
       (EN.Certificate.SharedKeys.v23673, maskMove535), (EN.Certificate.SharedKeys.v23813,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 209), mark43, mark209, template316, [
       (EN.Certificate.SharedKeys.v23674, maskMove535), (EN.Certificate.SharedKeys.v23820,
       maskMove1210)]⟩,
     ⟨(blockIndex 43), (blockIndex 211), mark43, mark211, template317, [
       (EN.Certificate.SharedKeys.v23712, maskMove545), (EN.Certificate.SharedKeys.v23859,
       maskMove1225)]⟩,
     ⟨(blockIndex 43), (blockIndex 212), mark43, mark212, template317, [
       (EN.Certificate.SharedKeys.v23713, maskMove545), (EN.Certificate.SharedKeys.v23860,
       maskMove1225)]⟩,
     ⟨(blockIndex 43), (blockIndex 214), mark43, mark214, template317, [
       (EN.Certificate.SharedKeys.v23714, maskMove545), (EN.Certificate.SharedKeys.v23861,
       maskMove1225)]⟩,
     ⟨(blockIndex 43), (blockIndex 215), mark43, mark215, template317, [
       (EN.Certificate.SharedKeys.v23692, maskMove545), (EN.Certificate.SharedKeys.v23840,
       maskMove1225)]⟩,
     ⟨(blockIndex 43), (blockIndex 216), mark43, mark216, template317, [
       (EN.Certificate.SharedKeys.v23699, maskMove545), (EN.Certificate.SharedKeys.v23847,
       maskMove1225)]⟩,
     ⟨(blockIndex 43), (blockIndex 217), mark43, mark217, template317, [
       (EN.Certificate.SharedKeys.v23706, maskMove545), (EN.Certificate.SharedKeys.v23854,
       maskMove1225)]⟩] (by checked_rfl)

end Representatives5152

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
