/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block325.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067

public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486



public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756

public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325TemplatesPart.B0000



public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828


public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539


public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032


public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053



public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018





public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234

public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P057




public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468

public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/


@[expose] public section

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9216


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 89), mark80, mark89, template354, [
      (EN.Certificate.SharedKeys.v26093, maskMove226), (EN.Certificate.SharedKeys.v30513,
      maskMove797)]⟩,
     ⟨(blockIndex 80), (blockIndex 90), mark80, mark90, template355, [
       (EN.Certificate.SharedKeys.v26289, maskMove230), (EN.Certificate.SharedKeys.v30547,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 91), mark80, mark91, template355, [
       (EN.Certificate.SharedKeys.v26300, maskMove229), (EN.Certificate.SharedKeys.v30555,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 92), mark80, mark92, template355, [
       (EN.Certificate.SharedKeys.v26287, maskMove229), (EN.Certificate.SharedKeys.v30528,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 93), mark80, mark93, template355, [
       (EN.Certificate.SharedKeys.v26307, maskMove229), (EN.Certificate.SharedKeys.v30582,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 94), mark80, mark94, template355, [
       (EN.Certificate.SharedKeys.v26304, maskMove229), (EN.Certificate.SharedKeys.v30580,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 95), mark80, mark95, template355, [
       (EN.Certificate.SharedKeys.v26311, maskMove229), (EN.Certificate.SharedKeys.v30573,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 96), mark80, mark96, template355, [
       (EN.Certificate.SharedKeys.v26309, maskMove229), (EN.Certificate.SharedKeys.v30568,
       maskMove800)]⟩,
     ⟨(blockIndex 80), (blockIndex 97), mark80, mark97, template356, [
       (EN.Certificate.SharedKeys.v26988, maskMove239), (EN.Certificate.SharedKeys.v30988,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 98), mark80, mark98, template356, [
       (EN.Certificate.SharedKeys.v26995, maskMove239), (EN.Certificate.SharedKeys.v30994,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 99), mark80, mark99, template356, [
       (EN.Certificate.SharedKeys.v27005, maskMove239), (EN.Certificate.SharedKeys.v31013,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 100), mark80, mark100, template356, [
       (EN.Certificate.SharedKeys.v27000, maskMove239), (EN.Certificate.SharedKeys.v31009,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 101), mark80, mark101, template356, [
       (EN.Certificate.SharedKeys.v27001, maskMove240), (EN.Certificate.SharedKeys.v30999,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 102), mark80, mark102, template356, [
       (EN.Certificate.SharedKeys.v27009, maskMove239), (EN.Certificate.SharedKeys.v31014,
       maskMove810)]⟩,
     ⟨(blockIndex 80), (blockIndex 103), mark80, mark103, template356, [
       (EN.Certificate.SharedKeys.v27007, maskMove239), (EN.Certificate.SharedKeys.v31011,
       maskMove811)]⟩,
     ⟨(blockIndex 80), (blockIndex 104), mark80, mark104, template357, [
       (EN.Certificate.SharedKeys.v27078, maskMove242), (EN.Certificate.SharedKeys.v31048,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 105), mark80, mark105, template357, [
       (EN.Certificate.SharedKeys.v27086, maskMove242), (EN.Certificate.SharedKeys.v31057,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 106), mark80, mark106, template357, [
       (EN.Certificate.SharedKeys.v27059, maskMove242), (EN.Certificate.SharedKeys.v31027,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 107), mark80, mark107, template357, [
       (EN.Certificate.SharedKeys.v27108, maskMove242), (EN.Certificate.SharedKeys.v31092,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 108), mark80, mark108, template357, [
       (EN.Certificate.SharedKeys.v27099, maskMove242), (EN.Certificate.SharedKeys.v31090,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 109), mark80, mark109, template357, [
       (EN.Certificate.SharedKeys.v27093, maskMove242), (EN.Certificate.SharedKeys.v31065,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 110), mark80, mark110, template357, [
       (EN.Certificate.SharedKeys.v27110, maskMove242), (EN.Certificate.SharedKeys.v31083,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 111), mark80, mark111, template357, [
       (EN.Certificate.SharedKeys.v27109, maskMove242), (EN.Certificate.SharedKeys.v31078,
       maskMove814)]⟩,
     ⟨(blockIndex 80), (blockIndex 133), mark80, mark133, template358, [
       (EN.Certificate.SharedKeys.v25387, maskMove350), (EN.Certificate.SharedKeys.v29031,
       maskMove927)]⟩,
     ⟨(blockIndex 80), (blockIndex 134), mark80, mark134, template358, [
       (EN.Certificate.SharedKeys.v25383, maskMove350), (EN.Certificate.SharedKeys.v29026,
       maskMove927)]⟩,
     ⟨(blockIndex 80), (blockIndex 135), mark80, mark135, template358, [
       (EN.Certificate.SharedKeys.v25369, maskMove350), (EN.Certificate.SharedKeys.v29010,
       maskMove927)]⟩,
     ⟨(blockIndex 80), (blockIndex 139), mark80, mark139, template358, [
       (EN.Certificate.SharedKeys.v25389, maskMove351), (EN.Certificate.SharedKeys.v29034,
       maskMove928)]⟩,
     ⟨(blockIndex 80), (blockIndex 140), mark80, mark140, template359, [
       (EN.Certificate.SharedKeys.v32129, maskMove364), (EN.Certificate.SharedKeys.v33101,
       maskMove942)]⟩,
     ⟨(blockIndex 80), (blockIndex 141), mark80, mark141, template359, [
       (EN.Certificate.SharedKeys.v32131, maskMove364), (EN.Certificate.SharedKeys.v33107,
       maskMove942)]⟩,
     ⟨(blockIndex 80), (blockIndex 142), mark80, mark142, template359, [
       (EN.Certificate.SharedKeys.v32128, maskMove364), (EN.Certificate.SharedKeys.v33116,
       maskMove942)]⟩,
     ⟨(blockIndex 80), (blockIndex 143), mark80, mark143, template359, [
       (EN.Certificate.SharedKeys.v32136, maskMove364), (EN.Certificate.SharedKeys.v33114,
       maskMove942)]⟩,
     ⟨(blockIndex 80), (blockIndex 144), mark80, mark144, template359, [
       (EN.Certificate.SharedKeys.v32130, maskMove364), (EN.Certificate.SharedKeys.v33101,
       maskMove943)]⟩] (by checked_rfl)

end Representatives9216

namespace Representatives9248


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 145), mark80, mark145, template359, [
      (EN.Certificate.SharedKeys.v32132, maskMove364), (EN.Certificate.SharedKeys.v33107,
      maskMove943)]⟩,
     ⟨(blockIndex 80), (blockIndex 146), mark80, mark146, template360, [
       (EN.Certificate.SharedKeys.v32180, maskMove369), (EN.Certificate.SharedKeys.v33143,
       maskMove945)]⟩,
     ⟨(blockIndex 80), (blockIndex 147), mark80, mark147, template360, [
       (EN.Certificate.SharedKeys.v32187, maskMove369), (EN.Certificate.SharedKeys.v33149,
       maskMove945)]⟩,
     ⟨(blockIndex 80), (blockIndex 148), mark80, mark148, template360, [
       (EN.Certificate.SharedKeys.v32163, maskMove369), (EN.Certificate.SharedKeys.v33125,
       maskMove945)]⟩,
     ⟨(blockIndex 80), (blockIndex 149), mark80, mark149, template360, [
       (EN.Certificate.SharedKeys.v32207, maskMove369), (EN.Certificate.SharedKeys.v33158,
       maskMove945)]⟩,
     ⟨(blockIndex 80), (blockIndex 150), mark80, mark150, template360, [
       (EN.Certificate.SharedKeys.v32205, maskMove369), (EN.Certificate.SharedKeys.v33156,
       maskMove945)]⟩,
     ⟨(blockIndex 80), (blockIndex 151), mark80, mark151, template360, [
       (EN.Certificate.SharedKeys.v32193, maskMove369), (EN.Certificate.SharedKeys.v33143,
       maskMove946)]⟩,
     ⟨(blockIndex 80), (blockIndex 152), mark80, mark152, template360, [
       (EN.Certificate.SharedKeys.v32198, maskMove369), (EN.Certificate.SharedKeys.v33149,
       maskMove946)]⟩,
     ⟨(blockIndex 80), (blockIndex 153), mark80, mark153, template361, [
       (EN.Certificate.SharedKeys.v32604, maskMove379), (EN.Certificate.SharedKeys.v33210,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 154), mark80, mark154, template361, [
       (EN.Certificate.SharedKeys.v32612, maskMove379), (EN.Certificate.SharedKeys.v33215,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 155), mark80, mark155, template361, [
       (EN.Certificate.SharedKeys.v32639, maskMove379), (EN.Certificate.SharedKeys.v33224,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 156), mark80, mark156, template361, [
       (EN.Certificate.SharedKeys.v32637, maskMove379), (EN.Certificate.SharedKeys.v33222,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 157), mark80, mark157, template361, [
       (EN.Certificate.SharedKeys.v32619, maskMove379), (EN.Certificate.SharedKeys.v33170,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 158), mark80, mark158, template361, [
       (EN.Certificate.SharedKeys.v32625, maskMove379), (EN.Certificate.SharedKeys.v33189,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 159), mark80, mark159, template361, [
       (EN.Certificate.SharedKeys.v32630, maskMove379), (EN.Certificate.SharedKeys.v33197,
       maskMove953)]⟩,
     ⟨(blockIndex 80), (blockIndex 160), mark80, mark160, template362, [
       (EN.Certificate.SharedKeys.v32670, maskMove382), (EN.Certificate.SharedKeys.v33288,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 161), mark80, mark161, template362, [
       (EN.Certificate.SharedKeys.v32678, maskMove382), (EN.Certificate.SharedKeys.v33293,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 162), mark80, mark162, template362, [
       (EN.Certificate.SharedKeys.v32651, maskMove382), (EN.Certificate.SharedKeys.v33237,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 163), mark80, mark163, template362, [
       (EN.Certificate.SharedKeys.v32705, maskMove382), (EN.Certificate.SharedKeys.v33302,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 164), mark80, mark164, template362, [
       (EN.Certificate.SharedKeys.v32703, maskMove382), (EN.Certificate.SharedKeys.v33300,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 165), mark80, mark165, template362, [
       (EN.Certificate.SharedKeys.v32685, maskMove382), (EN.Certificate.SharedKeys.v33248,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 166), mark80, mark166, template362, [
       (EN.Certificate.SharedKeys.v32691, maskMove382), (EN.Certificate.SharedKeys.v33267,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 167), mark80, mark167, template362, [
       (EN.Certificate.SharedKeys.v32696, maskMove382), (EN.Certificate.SharedKeys.v33275,
       maskMove955)]⟩,
     ⟨(blockIndex 80), (blockIndex 168), mark80, mark168, template363, [
       (EN.Certificate.SharedKeys.v28453, maskMove499), (EN.Certificate.SharedKeys.v31389,
       maskMove1073)]⟩,
     ⟨(blockIndex 80), (blockIndex 169), mark80, mark169, template363, [
       (EN.Certificate.SharedKeys.v28446, maskMove499), (EN.Certificate.SharedKeys.v31386,
       maskMove1072)]⟩,
     ⟨(blockIndex 80), (blockIndex 170), mark80, mark170, template363, [
       (EN.Certificate.SharedKeys.v28468, maskMove499), (EN.Certificate.SharedKeys.v31403,
       maskMove1072)]⟩,
     ⟨(blockIndex 80), (blockIndex 171), mark80, mark171, template363, [
       (EN.Certificate.SharedKeys.v28459, maskMove499), (EN.Certificate.SharedKeys.v31399,
       maskMove1072)]⟩,
     ⟨(blockIndex 80), (blockIndex 172), mark80, mark172, template363, [
       (EN.Certificate.SharedKeys.v28469, maskMove499), (EN.Certificate.SharedKeys.v31401,
       maskMove1073)]⟩,
     ⟨(blockIndex 80), (blockIndex 173), mark80, mark173, template363, [
       (EN.Certificate.SharedKeys.v28470, maskMove499), (EN.Certificate.SharedKeys.v31404,
       maskMove1072)]⟩,
     ⟨(blockIndex 80), (blockIndex 174), mark80, mark174, template364, [
       (EN.Certificate.SharedKeys.v28563, maskMove502), (EN.Certificate.SharedKeys.v31435,
       maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 175), mark80, mark175, template364, [
       (EN.Certificate.SharedKeys.v28556, maskMove502), (EN.Certificate.SharedKeys.v31443,
       maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 176), mark80, mark176, template364, [
       (EN.Certificate.SharedKeys.v28539, maskMove502), (EN.Certificate.SharedKeys.v31416,
       maskMove1076)]⟩] (by checked_rfl)

end Representatives9248

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9280


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 177), mark80, mark177, template364, [
      (EN.Certificate.SharedKeys.v28578, maskMove502), (EN.Certificate.SharedKeys.v31470,
      maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 178), mark80, mark178, template364, [
       (EN.Certificate.SharedKeys.v28569, maskMove502), (EN.Certificate.SharedKeys.v31468,
       maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 179), mark80, mark179, template364, [
       (EN.Certificate.SharedKeys.v28579, maskMove502), (EN.Certificate.SharedKeys.v31456,
       maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 180), mark80, mark180, template364, [
       (EN.Certificate.SharedKeys.v28580, maskMove502), (EN.Certificate.SharedKeys.v31461,
       maskMove1076)]⟩,
     ⟨(blockIndex 80), (blockIndex 181), mark80, mark181, template365, [
       (EN.Certificate.SharedKeys.v29105, maskMove515), (EN.Certificate.SharedKeys.v31746,
       maskMove1086)]⟩,
     ⟨(blockIndex 80), (blockIndex 182), mark80, mark182, template365, [
       (EN.Certificate.SharedKeys.v29097, maskMove515), (EN.Certificate.SharedKeys.v31743,
       maskMove1085)]⟩,
     ⟨(blockIndex 80), (blockIndex 183), mark80, mark183, template365, [
       (EN.Certificate.SharedKeys.v29127, maskMove515), (EN.Certificate.SharedKeys.v31765,
       maskMove1085)]⟩,
     ⟨(blockIndex 80), (blockIndex 184), mark80, mark184, template365, [
       (EN.Certificate.SharedKeys.v29118, maskMove515), (EN.Certificate.SharedKeys.v31761,
       maskMove1085)]⟩,
     ⟨(blockIndex 80), (blockIndex 185), mark80, mark185, template365, [
       (EN.Certificate.SharedKeys.v29112, maskMove515), (EN.Certificate.SharedKeys.v31751,
       maskMove1085)]⟩,
     ⟨(blockIndex 80), (blockIndex 186), mark80, mark186, template365, [
       (EN.Certificate.SharedKeys.v29128, maskMove515), (EN.Certificate.SharedKeys.v31763,
       maskMove1086)]⟩,
     ⟨(blockIndex 80), (blockIndex 187), mark80, mark187, template365, [
       (EN.Certificate.SharedKeys.v29129, maskMove515), (EN.Certificate.SharedKeys.v31766,
       maskMove1085)]⟩,
     ⟨(blockIndex 80), (blockIndex 188), mark80, mark188, template366, [
       (EN.Certificate.SharedKeys.v29237, maskMove517), (EN.Certificate.SharedKeys.v31800,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 189), mark80, mark189, template366, [
       (EN.Certificate.SharedKeys.v29229, maskMove517), (EN.Certificate.SharedKeys.v31809,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 190), mark80, mark190, template366, [
       (EN.Certificate.SharedKeys.v29210, maskMove517), (EN.Certificate.SharedKeys.v31779,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 191), mark80, mark191, template366, [
       (EN.Certificate.SharedKeys.v29259, maskMove517), (EN.Certificate.SharedKeys.v31844,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 192), mark80, mark192, template366, [
       (EN.Certificate.SharedKeys.v29250, maskMove517), (EN.Certificate.SharedKeys.v31842,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 193), mark80, mark193, template366, [
       (EN.Certificate.SharedKeys.v29244, maskMove517), (EN.Certificate.SharedKeys.v31817,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 194), mark80, mark194, template366, [
       (EN.Certificate.SharedKeys.v29260, maskMove517), (EN.Certificate.SharedKeys.v31830,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 195), mark80, mark195, template366, [
       (EN.Certificate.SharedKeys.v29261, maskMove517), (EN.Certificate.SharedKeys.v31835,
       maskMove1089)]⟩,
     ⟨(blockIndex 80), (blockIndex 196), mark80, mark196, template367, [
       (EN.Certificate.SharedKeys.v33321, maskMove563), (EN.Certificate.SharedKeys.v33567,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 197), mark80, mark197, template367, [
       (EN.Certificate.SharedKeys.v33327, maskMove563), (EN.Certificate.SharedKeys.v33572,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 198), mark80, mark198, template367, [
       (EN.Certificate.SharedKeys.v33333, maskMove563), (EN.Certificate.SharedKeys.v33581,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 199), mark80, mark199, template367, [
       (EN.Certificate.SharedKeys.v33331, maskMove563), (EN.Certificate.SharedKeys.v33579,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 200), mark80, mark200, template367, [
       (EN.Certificate.SharedKeys.v33321, maskMove564), (EN.Certificate.SharedKeys.v33546,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 201), mark80, mark201, template367, [
       (EN.Certificate.SharedKeys.v33313, maskMove564), (EN.Certificate.SharedKeys.v33537,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 202), mark80, mark202, template367, [
       (EN.Certificate.SharedKeys.v33327, maskMove564), (EN.Certificate.SharedKeys.v33554,
       maskMove1123)]⟩,
     ⟨(blockIndex 80), (blockIndex 203), mark80, mark203, template368, [
       (EN.Certificate.SharedKeys.v33359, maskMove566), (EN.Certificate.SharedKeys.v33645,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 204), mark80, mark204, template368, [
       (EN.Certificate.SharedKeys.v33365, maskMove566), (EN.Certificate.SharedKeys.v33650,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 205), mark80, mark205, template368, [
       (EN.Certificate.SharedKeys.v33341, maskMove566), (EN.Certificate.SharedKeys.v33594,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 206), mark80, mark206, template368, [
       (EN.Certificate.SharedKeys.v33371, maskMove566), (EN.Certificate.SharedKeys.v33659,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 207), mark80, mark207, template368, [
       (EN.Certificate.SharedKeys.v33369, maskMove566), (EN.Certificate.SharedKeys.v33657,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 208), mark80, mark208, template368, [
       (EN.Certificate.SharedKeys.v33359, maskMove567), (EN.Certificate.SharedKeys.v33624,
       maskMove1126)]⟩] (by checked_rfl)

end Representatives9280

namespace Representatives9312


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 209), mark80, mark209, template368, [
      (EN.Certificate.SharedKeys.v33351, maskMove567), (EN.Certificate.SharedKeys.v33615,
      maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 210), mark80, mark210, template368, [
       (EN.Certificate.SharedKeys.v33365, maskMove567), (EN.Certificate.SharedKeys.v33632,
       maskMove1126)]⟩,
     ⟨(blockIndex 80), (blockIndex 211), mark80, mark211, template369, [
       (EN.Certificate.SharedKeys.v33423, maskMove573), (EN.Certificate.SharedKeys.v33723,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 212), mark80, mark212, template369, [
       (EN.Certificate.SharedKeys.v33428, maskMove573), (EN.Certificate.SharedKeys.v33728,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 213), mark80, mark213, template369, [
       (EN.Certificate.SharedKeys.v33437, maskMove573), (EN.Certificate.SharedKeys.v33737,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 214), mark80, mark214, template369, [
       (EN.Certificate.SharedKeys.v33435, maskMove573), (EN.Certificate.SharedKeys.v33735,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 215), mark80, mark215, template369, [
       (EN.Certificate.SharedKeys.v33383, maskMove573), (EN.Certificate.SharedKeys.v33672,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 216), mark80, mark216, template369, [
       (EN.Certificate.SharedKeys.v33402, maskMove573), (EN.Certificate.SharedKeys.v33702,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 217), mark80, mark217, template369, [
       (EN.Certificate.SharedKeys.v33393, maskMove573), (EN.Certificate.SharedKeys.v33693,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 218), mark80, mark218, template369, [
       (EN.Certificate.SharedKeys.v33410, maskMove573), (EN.Certificate.SharedKeys.v33710,
       maskMove1136)]⟩,
     ⟨(blockIndex 80), (blockIndex 219), mark80, mark219, template370, [
       (EN.Certificate.SharedKeys.v33501, maskMove575), (EN.Certificate.SharedKeys.v33814,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 220), mark80, mark220, template370, [
       (EN.Certificate.SharedKeys.v33506, maskMove575), (EN.Certificate.SharedKeys.v33819,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 221), mark80, mark221, template370, [
       (EN.Certificate.SharedKeys.v33450, maskMove575), (EN.Certificate.SharedKeys.v33751,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 222), mark80, mark222, template370, [
       (EN.Certificate.SharedKeys.v33515, maskMove575), (EN.Certificate.SharedKeys.v33828,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 223), mark80, mark223, template370, [
       (EN.Certificate.SharedKeys.v33513, maskMove575), (EN.Certificate.SharedKeys.v33826,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 224), mark80, mark224, template370, [
       (EN.Certificate.SharedKeys.v33461, maskMove575), (EN.Certificate.SharedKeys.v33763,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 225), mark80, mark225, template370, [
       (EN.Certificate.SharedKeys.v33480, maskMove575), (EN.Certificate.SharedKeys.v33793,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 226), mark80, mark226, template370, [
       (EN.Certificate.SharedKeys.v33471, maskMove575), (EN.Certificate.SharedKeys.v33784,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 227), mark80, mark227, template370, [
       (EN.Certificate.SharedKeys.v33488, maskMove575), (EN.Certificate.SharedKeys.v33801,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 81), mark81, mark81, template353, [
       (EN.Certificate.SharedKeys.v19747, maskMove217), (EN.Certificate.SharedKeys.v23359,
       maskMove787)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), mark81, mark82, template353, [
       (EN.Certificate.SharedKeys.v19748, maskMove218), (EN.Certificate.SharedKeys.v23354,
       maskMove788)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), mark81, mark83, template353, [
       (EN.Certificate.SharedKeys.v19750, maskMove218), (EN.Certificate.SharedKeys.v23362,
       maskMove788)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), mark81, mark84, template354, [
       (EN.Certificate.SharedKeys.v26064, maskMove226), (EN.Certificate.SharedKeys.v30495,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), mark81, mark85, template354, [
       (EN.Certificate.SharedKeys.v26079, maskMove226), (EN.Certificate.SharedKeys.v30500,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), mark81, mark86, template354, [
       (EN.Certificate.SharedKeys.v26088, maskMove226), (EN.Certificate.SharedKeys.v30511,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), mark81, mark87, template354, [
       (EN.Certificate.SharedKeys.v26085, maskMove226), (EN.Certificate.SharedKeys.v30510,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 88), mark81, mark88, template354, [
       (EN.Certificate.SharedKeys.v26090, maskMove226), (EN.Certificate.SharedKeys.v30513,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 89), mark81, mark89, template354, [
       (EN.Certificate.SharedKeys.v26086, maskMove226), (EN.Certificate.SharedKeys.v30512,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 90), mark81, mark90, template355, [
       (EN.Certificate.SharedKeys.v26286, maskMove230), (EN.Certificate.SharedKeys.v30546,
       maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 91), mark81, mark91, template355, [
       (EN.Certificate.SharedKeys.v26299, maskMove229), (EN.Certificate.SharedKeys.v30554,
       maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 92), mark81, mark92, template355, [
       (EN.Certificate.SharedKeys.v26286, maskMove229), (EN.Certificate.SharedKeys.v30527,
       maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 93), mark81, mark93, template355, [
       (EN.Certificate.SharedKeys.v26304, maskMove229), (EN.Certificate.SharedKeys.v30580,
       maskMove800)]⟩] (by checked_rfl)

end Representatives9312

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9344


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 94), mark81, mark94, template355, [
      (EN.Certificate.SharedKeys.v26303, maskMove229), (EN.Certificate.SharedKeys.v30579,
      maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 95), mark81, mark95, template355, [
       (EN.Certificate.SharedKeys.v26306, maskMove229), (EN.Certificate.SharedKeys.v30572,
       maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 96), mark81, mark96, template355, [
       (EN.Certificate.SharedKeys.v26304, maskMove230), (EN.Certificate.SharedKeys.v30567,
       maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 97), mark81, mark97, template356, [
       (EN.Certificate.SharedKeys.v26986, maskMove239), (EN.Certificate.SharedKeys.v30987,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 98), mark81, mark98, template356, [
       (EN.Certificate.SharedKeys.v26994, maskMove239), (EN.Certificate.SharedKeys.v30993,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 99), mark81, mark99, template356, [
       (EN.Certificate.SharedKeys.v27000, maskMove239), (EN.Certificate.SharedKeys.v31009,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 100), mark81, mark100, template356, [
       (EN.Certificate.SharedKeys.v26998, maskMove239), (EN.Certificate.SharedKeys.v31008,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 101), mark81, mark101, template356, [
       (EN.Certificate.SharedKeys.v26999, maskMove239), (EN.Certificate.SharedKeys.v30998,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 102), mark81, mark102, template356, [
       (EN.Certificate.SharedKeys.v27004, maskMove239), (EN.Certificate.SharedKeys.v31011,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 103), mark81, mark103, template356, [
       (EN.Certificate.SharedKeys.v27002, maskMove239), (EN.Certificate.SharedKeys.v31010,
       maskMove810)]⟩,
     ⟨(blockIndex 81), (blockIndex 104), mark81, mark104, template357, [
       (EN.Certificate.SharedKeys.v27076, maskMove242), (EN.Certificate.SharedKeys.v31047,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 105), mark81, mark105, template357, [
       (EN.Certificate.SharedKeys.v27084, maskMove242), (EN.Certificate.SharedKeys.v31056,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 106), mark81, mark106, template357, [
       (EN.Certificate.SharedKeys.v27057, maskMove242), (EN.Certificate.SharedKeys.v31026,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 107), mark81, mark107, template357, [
       (EN.Certificate.SharedKeys.v27099, maskMove242), (EN.Certificate.SharedKeys.v31090,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 108), mark81, mark108, template357, [
       (EN.Certificate.SharedKeys.v27097, maskMove242), (EN.Certificate.SharedKeys.v31089,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 109), mark81, mark109, template357, [
       (EN.Certificate.SharedKeys.v27091, maskMove242), (EN.Certificate.SharedKeys.v31064,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 110), mark81, mark110, template357, [
       (EN.Certificate.SharedKeys.v27101, maskMove242), (EN.Certificate.SharedKeys.v31082,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 111), mark81, mark111, template357, [
       (EN.Certificate.SharedKeys.v27100, maskMove242), (EN.Certificate.SharedKeys.v31077,
       maskMove814)]⟩,
     ⟨(blockIndex 81), (blockIndex 134), mark81, mark134, template358, [
       (EN.Certificate.SharedKeys.v25382, maskMove350), (EN.Certificate.SharedKeys.v29025,
       maskMove927)]⟩,
     ⟨(blockIndex 81), (blockIndex 135), mark81, mark135, template358, [
       (EN.Certificate.SharedKeys.v25368, maskMove350), (EN.Certificate.SharedKeys.v29009,
       maskMove927)]⟩,
     ⟨(blockIndex 81), (blockIndex 139), mark81, mark139, template358, [
       (EN.Certificate.SharedKeys.v25385, maskMove351), (EN.Certificate.SharedKeys.v29029,
       maskMove928)]⟩,
     ⟨(blockIndex 81), (blockIndex 140), mark81, mark140, template359, [
       (EN.Certificate.SharedKeys.v32141, maskMove363), (EN.Certificate.SharedKeys.v33100,
       maskMove942)]⟩,
     ⟨(blockIndex 81), (blockIndex 141), mark81, mark141, template359, [
       (EN.Certificate.SharedKeys.v32146, maskMove363), (EN.Certificate.SharedKeys.v33106,
       maskMove942)]⟩,
     ⟨(blockIndex 81), (blockIndex 142), mark81, mark142, template359, [
       (EN.Certificate.SharedKeys.v32136, maskMove364), (EN.Certificate.SharedKeys.v33114,
       maskMove942)]⟩,
     ⟨(blockIndex 81), (blockIndex 143), mark81, mark143, template359, [
       (EN.Certificate.SharedKeys.v32153, maskMove363), (EN.Certificate.SharedKeys.v33113,
       maskMove942)]⟩,
     ⟨(blockIndex 81), (blockIndex 144), mark81, mark144, template359, [
       (EN.Certificate.SharedKeys.v32147, maskMove364), (EN.Certificate.SharedKeys.v33100,
       maskMove943)]⟩,
     ⟨(blockIndex 81), (blockIndex 145), mark81, mark145, template359, [
       (EN.Certificate.SharedKeys.v32150, maskMove363), (EN.Certificate.SharedKeys.v33106,
       maskMove943)]⟩,
     ⟨(blockIndex 81), (blockIndex 146), mark81, mark146, template360, [
       (EN.Certificate.SharedKeys.v32179, maskMove369), (EN.Certificate.SharedKeys.v33142,
       maskMove945)]⟩,
     ⟨(blockIndex 81), (blockIndex 147), mark81, mark147, template360, [
       (EN.Certificate.SharedKeys.v32186, maskMove369), (EN.Certificate.SharedKeys.v33148,
       maskMove945)]⟩,
     ⟨(blockIndex 81), (blockIndex 148), mark81, mark148, template360, [
       (EN.Certificate.SharedKeys.v32162, maskMove369), (EN.Certificate.SharedKeys.v33124,
       maskMove945)]⟩,
     ⟨(blockIndex 81), (blockIndex 149), mark81, mark149, template360, [
       (EN.Certificate.SharedKeys.v32205, maskMove369), (EN.Certificate.SharedKeys.v33156,
       maskMove945)]⟩,
     ⟨(blockIndex 81), (blockIndex 150), mark81, mark150, template360, [
       (EN.Certificate.SharedKeys.v32204, maskMove369), (EN.Certificate.SharedKeys.v33155,
       maskMove945)]⟩] (by checked_rfl)

end Representatives9344

namespace Representatives9376


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 151), mark81, mark151, template360, [
      (EN.Certificate.SharedKeys.v32192, maskMove369), (EN.Certificate.SharedKeys.v33142,
      maskMove946)]⟩,
     ⟨(blockIndex 81), (blockIndex 152), mark81, mark152, template360, [
       (EN.Certificate.SharedKeys.v32197, maskMove369), (EN.Certificate.SharedKeys.v33148,
       maskMove946)]⟩,
     ⟨(blockIndex 81), (blockIndex 153), mark81, mark153, template361, [
       (EN.Certificate.SharedKeys.v32603, maskMove379), (EN.Certificate.SharedKeys.v33209,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), mark81, mark154, template361, [
       (EN.Certificate.SharedKeys.v32611, maskMove379), (EN.Certificate.SharedKeys.v33214,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), mark81, mark155, template361, [
       (EN.Certificate.SharedKeys.v32637, maskMove379), (EN.Certificate.SharedKeys.v33222,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), mark81, mark156, template361, [
       (EN.Certificate.SharedKeys.v32636, maskMove379), (EN.Certificate.SharedKeys.v33221,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 157), mark81, mark157, template361, [
       (EN.Certificate.SharedKeys.v32618, maskMove379), (EN.Certificate.SharedKeys.v33169,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 158), mark81, mark158, template361, [
       (EN.Certificate.SharedKeys.v32624, maskMove379), (EN.Certificate.SharedKeys.v33188,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 159), mark81, mark159, template361, [
       (EN.Certificate.SharedKeys.v32629, maskMove379), (EN.Certificate.SharedKeys.v33196,
       maskMove953)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), mark81, mark160, template362, [
       (EN.Certificate.SharedKeys.v32669, maskMove382), (EN.Certificate.SharedKeys.v33287,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), mark81, mark161, template362, [
       (EN.Certificate.SharedKeys.v32677, maskMove382), (EN.Certificate.SharedKeys.v33292,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 162), mark81, mark162, template362, [
       (EN.Certificate.SharedKeys.v32650, maskMove382), (EN.Certificate.SharedKeys.v33236,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), mark81, mark163, template362, [
       (EN.Certificate.SharedKeys.v32703, maskMove382), (EN.Certificate.SharedKeys.v33300,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), mark81, mark164, template362, [
       (EN.Certificate.SharedKeys.v32702, maskMove382), (EN.Certificate.SharedKeys.v33299,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 165), mark81, mark165, template362, [
       (EN.Certificate.SharedKeys.v32684, maskMove382), (EN.Certificate.SharedKeys.v33247,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 166), mark81, mark166, template362, [
       (EN.Certificate.SharedKeys.v32690, maskMove382), (EN.Certificate.SharedKeys.v33266,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 167), mark81, mark167, template362, [
       (EN.Certificate.SharedKeys.v32695, maskMove382), (EN.Certificate.SharedKeys.v33274,
       maskMove955)]⟩,
     ⟨(blockIndex 81), (blockIndex 168), mark81, mark168, template363, [
       (EN.Certificate.SharedKeys.v28451, maskMove499), (EN.Certificate.SharedKeys.v31388,
       maskMove1073)]⟩,
     ⟨(blockIndex 81), (blockIndex 169), mark81, mark169, template363, [
       (EN.Certificate.SharedKeys.v28444, maskMove499), (EN.Certificate.SharedKeys.v31385,
       maskMove1072)]⟩,
     ⟨(blockIndex 81), (blockIndex 170), mark81, mark170, template363, [
       (EN.Certificate.SharedKeys.v28459, maskMove499), (EN.Certificate.SharedKeys.v31399,
       maskMove1072)]⟩,
     ⟨(blockIndex 81), (blockIndex 171), mark81, mark171, template363, [
       (EN.Certificate.SharedKeys.v28457, maskMove499), (EN.Certificate.SharedKeys.v31398,
       maskMove1072)]⟩,
     ⟨(blockIndex 81), (blockIndex 172), mark81, mark172, template363, [
       (EN.Certificate.SharedKeys.v28460, maskMove499), (EN.Certificate.SharedKeys.v31400,
       maskMove1072)]⟩,
     ⟨(blockIndex 81), (blockIndex 173), mark81, mark173, template363, [
       (EN.Certificate.SharedKeys.v28461, maskMove499), (EN.Certificate.SharedKeys.v31401,
       maskMove1072)]⟩,
     ⟨(blockIndex 81), (blockIndex 174), mark81, mark174, template364, [
       (EN.Certificate.SharedKeys.v28561, maskMove502), (EN.Certificate.SharedKeys.v31434,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 175), mark81, mark175, template364, [
       (EN.Certificate.SharedKeys.v28554, maskMove502), (EN.Certificate.SharedKeys.v31442,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 176), mark81, mark176, template364, [
       (EN.Certificate.SharedKeys.v28537, maskMove502), (EN.Certificate.SharedKeys.v31415,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 177), mark81, mark177, template364, [
       (EN.Certificate.SharedKeys.v28569, maskMove502), (EN.Certificate.SharedKeys.v31468,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 178), mark81, mark178, template364, [
       (EN.Certificate.SharedKeys.v28567, maskMove502), (EN.Certificate.SharedKeys.v31467,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 179), mark81, mark179, template364, [
       (EN.Certificate.SharedKeys.v28570, maskMove502), (EN.Certificate.SharedKeys.v31455,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 180), mark81, mark180, template364, [
       (EN.Certificate.SharedKeys.v28571, maskMove502), (EN.Certificate.SharedKeys.v31460,
       maskMove1076)]⟩,
     ⟨(blockIndex 81), (blockIndex 181), mark81, mark181, template365, [
       (EN.Certificate.SharedKeys.v29103, maskMove515), (EN.Certificate.SharedKeys.v31745,
       maskMove1086)]⟩,
     ⟨(blockIndex 81), (blockIndex 182), mark81, mark182, template365, [
       (EN.Certificate.SharedKeys.v29095, maskMove515), (EN.Certificate.SharedKeys.v31742,
       maskMove1085)]⟩] (by checked_rfl)

end Representatives9376

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9408


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 183), mark81, mark183, template365, [
      (EN.Certificate.SharedKeys.v29118, maskMove515), (EN.Certificate.SharedKeys.v31761,
      maskMove1085)]⟩,
     ⟨(blockIndex 81), (blockIndex 184), mark81, mark184, template365, [
       (EN.Certificate.SharedKeys.v29116, maskMove515), (EN.Certificate.SharedKeys.v31760,
       maskMove1085)]⟩,
     ⟨(blockIndex 81), (blockIndex 185), mark81, mark185, template365, [
       (EN.Certificate.SharedKeys.v29110, maskMove515), (EN.Certificate.SharedKeys.v31750,
       maskMove1085)]⟩,
     ⟨(blockIndex 81), (blockIndex 186), mark81, mark186, template365, [
       (EN.Certificate.SharedKeys.v29119, maskMove515), (EN.Certificate.SharedKeys.v31762,
       maskMove1085)]⟩,
     ⟨(blockIndex 81), (blockIndex 187), mark81, mark187, template365, [
       (EN.Certificate.SharedKeys.v29120, maskMove515), (EN.Certificate.SharedKeys.v31763,
       maskMove1085)]⟩,
     ⟨(blockIndex 81), (blockIndex 188), mark81, mark188, template366, [
       (EN.Certificate.SharedKeys.v29235, maskMove517), (EN.Certificate.SharedKeys.v31799,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 189), mark81, mark189, template366, [
       (EN.Certificate.SharedKeys.v29227, maskMove517), (EN.Certificate.SharedKeys.v31808,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 190), mark81, mark190, template366, [
       (EN.Certificate.SharedKeys.v29208, maskMove517), (EN.Certificate.SharedKeys.v31778,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 191), mark81, mark191, template366, [
       (EN.Certificate.SharedKeys.v29250, maskMove517), (EN.Certificate.SharedKeys.v31842,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 192), mark81, mark192, template366, [
       (EN.Certificate.SharedKeys.v29248, maskMove517), (EN.Certificate.SharedKeys.v31841,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 193), mark81, mark193, template366, [
       (EN.Certificate.SharedKeys.v29242, maskMove517), (EN.Certificate.SharedKeys.v31816,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 194), mark81, mark194, template366, [
       (EN.Certificate.SharedKeys.v29251, maskMove517), (EN.Certificate.SharedKeys.v31829,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 195), mark81, mark195, template366, [
       (EN.Certificate.SharedKeys.v29252, maskMove517), (EN.Certificate.SharedKeys.v31834,
       maskMove1089)]⟩,
     ⟨(blockIndex 81), (blockIndex 196), mark81, mark196, template367, [
       (EN.Certificate.SharedKeys.v33319, maskMove563), (EN.Certificate.SharedKeys.v33566,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 197), mark81, mark197, template367, [
       (EN.Certificate.SharedKeys.v33325, maskMove563), (EN.Certificate.SharedKeys.v33571,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 198), mark81, mark198, template367, [
       (EN.Certificate.SharedKeys.v33331, maskMove563), (EN.Certificate.SharedKeys.v33579,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 199), mark81, mark199, template367, [
       (EN.Certificate.SharedKeys.v33329, maskMove563), (EN.Certificate.SharedKeys.v33578,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 200), mark81, mark200, template367, [
       (EN.Certificate.SharedKeys.v33320, maskMove564), (EN.Certificate.SharedKeys.v33545,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 201), mark81, mark201, template367, [
       (EN.Certificate.SharedKeys.v33312, maskMove564), (EN.Certificate.SharedKeys.v33536,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 202), mark81, mark202, template367, [
       (EN.Certificate.SharedKeys.v33326, maskMove564), (EN.Certificate.SharedKeys.v33553,
       maskMove1123)]⟩,
     ⟨(blockIndex 81), (blockIndex 203), mark81, mark203, template368, [
       (EN.Certificate.SharedKeys.v33357, maskMove566), (EN.Certificate.SharedKeys.v33644,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 204), mark81, mark204, template368, [
       (EN.Certificate.SharedKeys.v33363, maskMove566), (EN.Certificate.SharedKeys.v33649,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 205), mark81, mark205, template368, [
       (EN.Certificate.SharedKeys.v33340, maskMove566), (EN.Certificate.SharedKeys.v33593,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 206), mark81, mark206, template368, [
       (EN.Certificate.SharedKeys.v33369, maskMove566), (EN.Certificate.SharedKeys.v33657,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), mark81, mark207, template368, [
       (EN.Certificate.SharedKeys.v33367, maskMove566), (EN.Certificate.SharedKeys.v33656,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 208), mark81, mark208, template368, [
       (EN.Certificate.SharedKeys.v33358, maskMove567), (EN.Certificate.SharedKeys.v33623,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), mark81, mark209, template368, [
       (EN.Certificate.SharedKeys.v33350, maskMove567), (EN.Certificate.SharedKeys.v33614,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 210), mark81, mark210, template368, [
       (EN.Certificate.SharedKeys.v33364, maskMove567), (EN.Certificate.SharedKeys.v33631,
       maskMove1126)]⟩,
     ⟨(blockIndex 81), (blockIndex 211), mark81, mark211, template369, [
       (EN.Certificate.SharedKeys.v33422, maskMove573), (EN.Certificate.SharedKeys.v33722,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 212), mark81, mark212, template369, [
       (EN.Certificate.SharedKeys.v33427, maskMove573), (EN.Certificate.SharedKeys.v33727,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 213), mark81, mark213, template369, [
       (EN.Certificate.SharedKeys.v33435, maskMove573), (EN.Certificate.SharedKeys.v33735,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), mark81, mark214, template369, [
       (EN.Certificate.SharedKeys.v33434, maskMove573), (EN.Certificate.SharedKeys.v33734,
       maskMove1136)]⟩] (by checked_rfl)

end Representatives9408

namespace Representatives9440


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 215), mark81, mark215, template369, [
      (EN.Certificate.SharedKeys.v33382, maskMove573), (EN.Certificate.SharedKeys.v33671,
      maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 216), mark81, mark216, template369, [
       (EN.Certificate.SharedKeys.v33401, maskMove573), (EN.Certificate.SharedKeys.v33701,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 217), mark81, mark217, template369, [
       (EN.Certificate.SharedKeys.v33392, maskMove573), (EN.Certificate.SharedKeys.v33692,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 218), mark81, mark218, template369, [
       (EN.Certificate.SharedKeys.v33409, maskMove573), (EN.Certificate.SharedKeys.v33709,
       maskMove1136)]⟩,
     ⟨(blockIndex 81), (blockIndex 219), mark81, mark219, template370, [
       (EN.Certificate.SharedKeys.v33500, maskMove575), (EN.Certificate.SharedKeys.v33813,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 220), mark81, mark220, template370, [
       (EN.Certificate.SharedKeys.v33505, maskMove575), (EN.Certificate.SharedKeys.v33818,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 221), mark81, mark221, template370, [
       (EN.Certificate.SharedKeys.v33449, maskMove575), (EN.Certificate.SharedKeys.v33750,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 222), mark81, mark222, template370, [
       (EN.Certificate.SharedKeys.v33513, maskMove575), (EN.Certificate.SharedKeys.v33826,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 223), mark81, mark223, template370, [
       (EN.Certificate.SharedKeys.v33512, maskMove575), (EN.Certificate.SharedKeys.v33825,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 224), mark81, mark224, template370, [
       (EN.Certificate.SharedKeys.v33460, maskMove575), (EN.Certificate.SharedKeys.v33762,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 225), mark81, mark225, template370, [
       (EN.Certificate.SharedKeys.v33479, maskMove575), (EN.Certificate.SharedKeys.v33792,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 226), mark81, mark226, template370, [
       (EN.Certificate.SharedKeys.v33470, maskMove575), (EN.Certificate.SharedKeys.v33783,
       maskMove1139)]⟩,
     ⟨(blockIndex 81), (blockIndex 227), mark81, mark227, template370, [
       (EN.Certificate.SharedKeys.v33487, maskMove575), (EN.Certificate.SharedKeys.v33800,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), mark82, mark82, template353, [
       (EN.Certificate.SharedKeys.v19752, maskMove217), (EN.Certificate.SharedKeys.v23353,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), mark82, mark83, template353, [
       (EN.Certificate.SharedKeys.v19755, maskMove217), (EN.Certificate.SharedKeys.v23358,
       maskMove787)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), mark82, mark84, template354, [
       (EN.Certificate.SharedKeys.v26068, maskMove226), (EN.Certificate.SharedKeys.v30494,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), mark82, mark85, template354, [
       (EN.Certificate.SharedKeys.v26083, maskMove226), (EN.Certificate.SharedKeys.v30499,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), mark82, mark86, template354, [
       (EN.Certificate.SharedKeys.v26101, maskMove226), (EN.Certificate.SharedKeys.v30505,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 87), mark82, mark87, template354, [
       (EN.Certificate.SharedKeys.v26089, maskMove226), (EN.Certificate.SharedKeys.v30504,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 88), mark82, mark88, template354, [
       (EN.Certificate.SharedKeys.v26104, maskMove226), (EN.Certificate.SharedKeys.v30508,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 89), mark82, mark89, template354, [
       (EN.Certificate.SharedKeys.v26094, maskMove226), (EN.Certificate.SharedKeys.v30507,
       maskMove796)]⟩,
     ⟨(blockIndex 82), (blockIndex 90), mark82, mark90, template355, [
       (EN.Certificate.SharedKeys.v26290, maskMove230), (EN.Certificate.SharedKeys.v30545,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 91), mark82, mark91, template355, [
       (EN.Certificate.SharedKeys.v26301, maskMove229), (EN.Certificate.SharedKeys.v30553,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 92), mark82, mark92, template355, [
       (EN.Certificate.SharedKeys.v26288, maskMove229), (EN.Certificate.SharedKeys.v30526,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 93), mark82, mark93, template355, [
       (EN.Certificate.SharedKeys.v26308, maskMove229), (EN.Certificate.SharedKeys.v30577,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 94), mark82, mark94, template355, [
       (EN.Certificate.SharedKeys.v26305, maskMove229), (EN.Certificate.SharedKeys.v30576,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 95), mark82, mark95, template355, [
       (EN.Certificate.SharedKeys.v26314, maskMove229), (EN.Certificate.SharedKeys.v30571,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 96), mark82, mark96, template355, [
       (EN.Certificate.SharedKeys.v26310, maskMove230), (EN.Certificate.SharedKeys.v30566,
       maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 97), mark82, mark97, template356, [
       (EN.Certificate.SharedKeys.v26989, maskMove239), (EN.Certificate.SharedKeys.v30986,
       maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 98), mark82, mark98, template356, [
       (EN.Certificate.SharedKeys.v26995, maskMove240), (EN.Certificate.SharedKeys.v30992,
       maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 99), mark82, mark99, template356, [
       (EN.Certificate.SharedKeys.v27006, maskMove239), (EN.Certificate.SharedKeys.v31003,
       maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 100), mark82, mark100, template356, [
       (EN.Certificate.SharedKeys.v27001, maskMove239), (EN.Certificate.SharedKeys.v31002,
       maskMove810)]⟩] (by checked_rfl)

end Representatives9440

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9472


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 101), mark82, mark101, template356, [
      (EN.Certificate.SharedKeys.v27000, maskMove240), (EN.Certificate.SharedKeys.v30997,
      maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 102), mark82, mark102, template356, [
       (EN.Certificate.SharedKeys.v27008, maskMove240), (EN.Certificate.SharedKeys.v31006,
       maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 103), mark82, mark103, template356, [
       (EN.Certificate.SharedKeys.v27007, maskMove240), (EN.Certificate.SharedKeys.v31005,
       maskMove810)]⟩,
     ⟨(blockIndex 82), (blockIndex 104), mark82, mark104, template357, [
       (EN.Certificate.SharedKeys.v27077, maskMove242), (EN.Certificate.SharedKeys.v31046,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 105), mark82, mark105, template357, [
       (EN.Certificate.SharedKeys.v27085, maskMove242), (EN.Certificate.SharedKeys.v31055,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 106), mark82, mark106, template357, [
       (EN.Certificate.SharedKeys.v27058, maskMove242), (EN.Certificate.SharedKeys.v31025,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 107), mark82, mark107, template357, [
       (EN.Certificate.SharedKeys.v27104, maskMove242), (EN.Certificate.SharedKeys.v31087,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 108), mark82, mark108, template357, [
       (EN.Certificate.SharedKeys.v27098, maskMove242), (EN.Certificate.SharedKeys.v31086,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 109), mark82, mark109, template357, [
       (EN.Certificate.SharedKeys.v27092, maskMove242), (EN.Certificate.SharedKeys.v31063,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 110), mark82, mark110, template357, [
       (EN.Certificate.SharedKeys.v27106, maskMove242), (EN.Certificate.SharedKeys.v31081,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 111), mark82, mark111, template357, [
       (EN.Certificate.SharedKeys.v27105, maskMove242), (EN.Certificate.SharedKeys.v31076,
       maskMove814)]⟩,
     ⟨(blockIndex 82), (blockIndex 135), mark82, mark135, template358, [
       (EN.Certificate.SharedKeys.v25367, maskMove350), (EN.Certificate.SharedKeys.v29008,
       maskMove927)]⟩,
     ⟨(blockIndex 82), (blockIndex 139), mark82, mark139, template358, [
       (EN.Certificate.SharedKeys.v25371, maskMove351), (EN.Certificate.SharedKeys.v29013,
       maskMove928)]⟩,
     ⟨(blockIndex 82), (blockIndex 140), mark82, mark140, template359, [
       (EN.Certificate.SharedKeys.v32140, maskMove364), (EN.Certificate.SharedKeys.v33099,
       maskMove942)]⟩,
     ⟨(blockIndex 82), (blockIndex 141), mark82, mark141, template359, [
       (EN.Certificate.SharedKeys.v32145, maskMove363), (EN.Certificate.SharedKeys.v33105,
       maskMove942)]⟩,
     ⟨(blockIndex 82), (blockIndex 142), mark82, mark142, template359, [
       (EN.Certificate.SharedKeys.v32133, maskMove364), (EN.Certificate.SharedKeys.v33111,
       maskMove942)]⟩,
     ⟨(blockIndex 82), (blockIndex 143), mark82, mark143, template359, [
       (EN.Certificate.SharedKeys.v32152, maskMove363), (EN.Certificate.SharedKeys.v33110,
       maskMove942)]⟩,
     ⟨(blockIndex 82), (blockIndex 144), mark82, mark144, template359, [
       (EN.Certificate.SharedKeys.v32145, maskMove364), (EN.Certificate.SharedKeys.v33099,
       maskMove943)]⟩,
     ⟨(blockIndex 82), (blockIndex 145), mark82, mark145, template359, [
       (EN.Certificate.SharedKeys.v32149, maskMove364), (EN.Certificate.SharedKeys.v33105,
       maskMove943)]⟩,
     ⟨(blockIndex 82), (blockIndex 146), mark82, mark146, template360, [
       (EN.Certificate.SharedKeys.v32178, maskMove369), (EN.Certificate.SharedKeys.v33141,
       maskMove945)]⟩,
     ⟨(blockIndex 82), (blockIndex 147), mark82, mark147, template360, [
       (EN.Certificate.SharedKeys.v32185, maskMove369), (EN.Certificate.SharedKeys.v33147,
       maskMove945)]⟩,
     ⟨(blockIndex 82), (blockIndex 148), mark82, mark148, template360, [
       (EN.Certificate.SharedKeys.v32161, maskMove369), (EN.Certificate.SharedKeys.v33123,
       maskMove945)]⟩,
     ⟨(blockIndex 82), (blockIndex 149), mark82, mark149, template360, [
       (EN.Certificate.SharedKeys.v32202, maskMove369), (EN.Certificate.SharedKeys.v33153,
       maskMove945)]⟩,
     ⟨(blockIndex 82), (blockIndex 150), mark82, mark150, template360, [
       (EN.Certificate.SharedKeys.v32201, maskMove369), (EN.Certificate.SharedKeys.v33152,
       maskMove945)]⟩,
     ⟨(blockIndex 82), (blockIndex 151), mark82, mark151, template360, [
       (EN.Certificate.SharedKeys.v32191, maskMove369), (EN.Certificate.SharedKeys.v33141,
       maskMove946)]⟩,
     ⟨(blockIndex 82), (blockIndex 152), mark82, mark152, template360, [
       (EN.Certificate.SharedKeys.v32196, maskMove369), (EN.Certificate.SharedKeys.v33147,
       maskMove946)]⟩,
     ⟨(blockIndex 82), (blockIndex 153), mark82, mark153, template361, [
       (EN.Certificate.SharedKeys.v32602, maskMove379), (EN.Certificate.SharedKeys.v33208,
       maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 154), mark82, mark154, template361, [
       (EN.Certificate.SharedKeys.v32610, maskMove379), (EN.Certificate.SharedKeys.v33213,
       maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 155), mark82, mark155, template361, [
       (EN.Certificate.SharedKeys.v32634, maskMove379), (EN.Certificate.SharedKeys.v33219,
       maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 156), mark82, mark156, template361, [
       (EN.Certificate.SharedKeys.v32633, maskMove379), (EN.Certificate.SharedKeys.v33218,
       maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 157), mark82, mark157, template361, [
       (EN.Certificate.SharedKeys.v32617, maskMove379), (EN.Certificate.SharedKeys.v33168,
       maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 158), mark82, mark158, template361, [
       (EN.Certificate.SharedKeys.v32623, maskMove379), (EN.Certificate.SharedKeys.v33187,
       maskMove953)]⟩] (by checked_rfl)

end Representatives9472

namespace Representatives9504


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 159), mark82, mark159, template361, [
      (EN.Certificate.SharedKeys.v32628, maskMove379), (EN.Certificate.SharedKeys.v33195,
      maskMove953)]⟩,
     ⟨(blockIndex 82), (blockIndex 160), mark82, mark160, template362, [
       (EN.Certificate.SharedKeys.v32668, maskMove382), (EN.Certificate.SharedKeys.v33286,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 161), mark82, mark161, template362, [
       (EN.Certificate.SharedKeys.v32676, maskMove382), (EN.Certificate.SharedKeys.v33291,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 162), mark82, mark162, template362, [
       (EN.Certificate.SharedKeys.v32649, maskMove382), (EN.Certificate.SharedKeys.v33235,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 163), mark82, mark163, template362, [
       (EN.Certificate.SharedKeys.v32700, maskMove382), (EN.Certificate.SharedKeys.v33297,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 164), mark82, mark164, template362, [
       (EN.Certificate.SharedKeys.v32699, maskMove382), (EN.Certificate.SharedKeys.v33296,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 165), mark82, mark165, template362, [
       (EN.Certificate.SharedKeys.v32683, maskMove382), (EN.Certificate.SharedKeys.v33246,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 166), mark82, mark166, template362, [
       (EN.Certificate.SharedKeys.v32689, maskMove382), (EN.Certificate.SharedKeys.v33265,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 167), mark82, mark167, template362, [
       (EN.Certificate.SharedKeys.v32694, maskMove382), (EN.Certificate.SharedKeys.v33273,
       maskMove955)]⟩,
     ⟨(blockIndex 82), (blockIndex 168), mark82, mark168, template363, [
       (EN.Certificate.SharedKeys.v28452, maskMove499), (EN.Certificate.SharedKeys.v31387,
       maskMove1073)]⟩,
     ⟨(blockIndex 82), (blockIndex 169), mark82, mark169, template363, [
       (EN.Certificate.SharedKeys.v28445, maskMove499), (EN.Certificate.SharedKeys.v31384,
       maskMove1072)]⟩,
     ⟨(blockIndex 82), (blockIndex 170), mark82, mark170, template363, [
       (EN.Certificate.SharedKeys.v28464, maskMove499), (EN.Certificate.SharedKeys.v31393,
       maskMove1072)]⟩,
     ⟨(blockIndex 82), (blockIndex 171), mark82, mark171, template363, [
       (EN.Certificate.SharedKeys.v28458, maskMove499), (EN.Certificate.SharedKeys.v31392,
       maskMove1072)]⟩,
     ⟨(blockIndex 82), (blockIndex 172), mark82, mark172, template363, [
       (EN.Certificate.SharedKeys.v28465, maskMove499), (EN.Certificate.SharedKeys.v31395,
       maskMove1072)]⟩,
     ⟨(blockIndex 82), (blockIndex 173), mark82, mark173, template363, [
       (EN.Certificate.SharedKeys.v28466, maskMove499), (EN.Certificate.SharedKeys.v31396,
       maskMove1072)]⟩,
     ⟨(blockIndex 82), (blockIndex 174), mark82, mark174, template364, [
       (EN.Certificate.SharedKeys.v28562, maskMove502), (EN.Certificate.SharedKeys.v31433,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 175), mark82, mark175, template364, [
       (EN.Certificate.SharedKeys.v28555, maskMove502), (EN.Certificate.SharedKeys.v31441,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 176), mark82, mark176, template364, [
       (EN.Certificate.SharedKeys.v28538, maskMove502), (EN.Certificate.SharedKeys.v31414,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 177), mark82, mark177, template364, [
       (EN.Certificate.SharedKeys.v28574, maskMove502), (EN.Certificate.SharedKeys.v31465,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 178), mark82, mark178, template364, [
       (EN.Certificate.SharedKeys.v28568, maskMove502), (EN.Certificate.SharedKeys.v31464,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 179), mark82, mark179, template364, [
       (EN.Certificate.SharedKeys.v28575, maskMove502), (EN.Certificate.SharedKeys.v31454,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 180), mark82, mark180, template364, [
       (EN.Certificate.SharedKeys.v28576, maskMove502), (EN.Certificate.SharedKeys.v31459,
       maskMove1076)]⟩,
     ⟨(blockIndex 82), (blockIndex 181), mark82, mark181, template365, [
       (EN.Certificate.SharedKeys.v29104, maskMove515), (EN.Certificate.SharedKeys.v31744,
       maskMove1086)]⟩,
     ⟨(blockIndex 82), (blockIndex 182), mark82, mark182, template365, [
       (EN.Certificate.SharedKeys.v29096, maskMove515), (EN.Certificate.SharedKeys.v31741,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 183), mark82, mark183, template365, [
       (EN.Certificate.SharedKeys.v29123, maskMove515), (EN.Certificate.SharedKeys.v31755,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 184), mark82, mark184, template365, [
       (EN.Certificate.SharedKeys.v29117, maskMove515), (EN.Certificate.SharedKeys.v31754,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 185), mark82, mark185, template365, [
       (EN.Certificate.SharedKeys.v29111, maskMove515), (EN.Certificate.SharedKeys.v31749,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 186), mark82, mark186, template365, [
       (EN.Certificate.SharedKeys.v29124, maskMove515), (EN.Certificate.SharedKeys.v31757,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 187), mark82, mark187, template365, [
       (EN.Certificate.SharedKeys.v29125, maskMove515), (EN.Certificate.SharedKeys.v31758,
       maskMove1085)]⟩,
     ⟨(blockIndex 82), (blockIndex 188), mark82, mark188, template366, [
       (EN.Certificate.SharedKeys.v29236, maskMove517), (EN.Certificate.SharedKeys.v31798,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 189), mark82, mark189, template366, [
       (EN.Certificate.SharedKeys.v29228, maskMove517), (EN.Certificate.SharedKeys.v31807,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 190), mark82, mark190, template366, [
       (EN.Certificate.SharedKeys.v29209, maskMove517), (EN.Certificate.SharedKeys.v31777,
       maskMove1089)]⟩] (by checked_rfl)

end Representatives9504

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9536


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 191), mark82, mark191, template366, [
      (EN.Certificate.SharedKeys.v29255, maskMove517), (EN.Certificate.SharedKeys.v31839,
      maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 192), mark82, mark192, template366, [
       (EN.Certificate.SharedKeys.v29249, maskMove517), (EN.Certificate.SharedKeys.v31838,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 193), mark82, mark193, template366, [
       (EN.Certificate.SharedKeys.v29243, maskMove517), (EN.Certificate.SharedKeys.v31815,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 194), mark82, mark194, template366, [
       (EN.Certificate.SharedKeys.v29256, maskMove517), (EN.Certificate.SharedKeys.v31828,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 195), mark82, mark195, template366, [
       (EN.Certificate.SharedKeys.v29257, maskMove517), (EN.Certificate.SharedKeys.v31833,
       maskMove1089)]⟩,
     ⟨(blockIndex 82), (blockIndex 196), mark82, mark196, template367, [
       (EN.Certificate.SharedKeys.v33320, maskMove563), (EN.Certificate.SharedKeys.v33565,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 197), mark82, mark197, template367, [
       (EN.Certificate.SharedKeys.v33326, maskMove563), (EN.Certificate.SharedKeys.v33570,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 198), mark82, mark198, template367, [
       (EN.Certificate.SharedKeys.v33331, maskMove564), (EN.Certificate.SharedKeys.v33576,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 199), mark82, mark199, template367, [
       (EN.Certificate.SharedKeys.v33330, maskMove563), (EN.Certificate.SharedKeys.v33575,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 200), mark82, mark200, template367, [
       (EN.Certificate.SharedKeys.v33319, maskMove564), (EN.Certificate.SharedKeys.v33544,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 201), mark82, mark201, template367, [
       (EN.Certificate.SharedKeys.v33311, maskMove564), (EN.Certificate.SharedKeys.v33535,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 202), mark82, mark202, template367, [
       (EN.Certificate.SharedKeys.v33325, maskMove564), (EN.Certificate.SharedKeys.v33552,
       maskMove1123)]⟩,
     ⟨(blockIndex 82), (blockIndex 203), mark82, mark203, template368, [
       (EN.Certificate.SharedKeys.v33358, maskMove566), (EN.Certificate.SharedKeys.v33643,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 204), mark82, mark204, template368, [
       (EN.Certificate.SharedKeys.v33364, maskMove566), (EN.Certificate.SharedKeys.v33648,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 205), mark82, mark205, template368, [
       (EN.Certificate.SharedKeys.v33340, maskMove567), (EN.Certificate.SharedKeys.v33592,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 206), mark82, mark206, template368, [
       (EN.Certificate.SharedKeys.v33369, maskMove567), (EN.Certificate.SharedKeys.v33654,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 207), mark82, mark207, template368, [
       (EN.Certificate.SharedKeys.v33368, maskMove566), (EN.Certificate.SharedKeys.v33653,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 208), mark82, mark208, template368, [
       (EN.Certificate.SharedKeys.v33357, maskMove567), (EN.Certificate.SharedKeys.v33622,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 209), mark82, mark209, template368, [
       (EN.Certificate.SharedKeys.v33349, maskMove567), (EN.Certificate.SharedKeys.v33613,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 210), mark82, mark210, template368, [
       (EN.Certificate.SharedKeys.v33363, maskMove567), (EN.Certificate.SharedKeys.v33630,
       maskMove1126)]⟩,
     ⟨(blockIndex 82), (blockIndex 211), mark82, mark211, template369, [
       (EN.Certificate.SharedKeys.v33421, maskMove573), (EN.Certificate.SharedKeys.v33721,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 212), mark82, mark212, template369, [
       (EN.Certificate.SharedKeys.v33426, maskMove573), (EN.Certificate.SharedKeys.v33726,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 213), mark82, mark213, template369, [
       (EN.Certificate.SharedKeys.v33432, maskMove573), (EN.Certificate.SharedKeys.v33732,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 214), mark82, mark214, template369, [
       (EN.Certificate.SharedKeys.v33431, maskMove573), (EN.Certificate.SharedKeys.v33731,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 215), mark82, mark215, template369, [
       (EN.Certificate.SharedKeys.v33381, maskMove573), (EN.Certificate.SharedKeys.v33670,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 216), mark82, mark216, template369, [
       (EN.Certificate.SharedKeys.v33400, maskMove573), (EN.Certificate.SharedKeys.v33700,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 217), mark82, mark217, template369, [
       (EN.Certificate.SharedKeys.v33391, maskMove573), (EN.Certificate.SharedKeys.v33691,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 218), mark82, mark218, template369, [
       (EN.Certificate.SharedKeys.v33408, maskMove573), (EN.Certificate.SharedKeys.v33708,
       maskMove1136)]⟩,
     ⟨(blockIndex 82), (blockIndex 219), mark82, mark219, template370, [
       (EN.Certificate.SharedKeys.v33499, maskMove575), (EN.Certificate.SharedKeys.v33812,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 220), mark82, mark220, template370, [
       (EN.Certificate.SharedKeys.v33504, maskMove575), (EN.Certificate.SharedKeys.v33817,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 221), mark82, mark221, template370, [
       (EN.Certificate.SharedKeys.v33448, maskMove575), (EN.Certificate.SharedKeys.v33749,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 222), mark82, mark222, template370, [
       (EN.Certificate.SharedKeys.v33510, maskMove575), (EN.Certificate.SharedKeys.v33823,
       maskMove1139)]⟩] (by checked_rfl)

end Representatives9536

namespace Representatives9568


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 223), mark82, mark223, template370, [
      (EN.Certificate.SharedKeys.v33509, maskMove575), (EN.Certificate.SharedKeys.v33822,
      maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 224), mark82, mark224, template370, [
       (EN.Certificate.SharedKeys.v33459, maskMove575), (EN.Certificate.SharedKeys.v33761,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 225), mark82, mark225, template370, [
       (EN.Certificate.SharedKeys.v33478, maskMove575), (EN.Certificate.SharedKeys.v33791,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 226), mark82, mark226, template370, [
       (EN.Certificate.SharedKeys.v33469, maskMove575), (EN.Certificate.SharedKeys.v33782,
       maskMove1139)]⟩,
     ⟨(blockIndex 82), (blockIndex 227), mark82, mark227, template370, [
       (EN.Certificate.SharedKeys.v33486, maskMove575), (EN.Certificate.SharedKeys.v33799,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template353, [
       (EN.Certificate.SharedKeys.v19759, maskMove217), (EN.Certificate.SharedKeys.v23369,
       maskMove787)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), mark83, mark84, template354, [
       (EN.Certificate.SharedKeys.v26066, maskMove226), (EN.Certificate.SharedKeys.v30497,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), mark83, mark85, template354, [
       (EN.Certificate.SharedKeys.v26081, maskMove226), (EN.Certificate.SharedKeys.v30502,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), mark83, mark86, template354, [
       (EN.Certificate.SharedKeys.v26097, maskMove226), (EN.Certificate.SharedKeys.v30517,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), mark83, mark87, template354, [
       (EN.Certificate.SharedKeys.v26087, maskMove226), (EN.Certificate.SharedKeys.v30514,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 88), mark83, mark88, template354, [
       (EN.Certificate.SharedKeys.v26099, maskMove226), (EN.Certificate.SharedKeys.v30517,
       maskMove797)]⟩,
     ⟨(blockIndex 83), (blockIndex 89), mark83, mark89, template354, [
       (EN.Certificate.SharedKeys.v26092, maskMove226), (EN.Certificate.SharedKeys.v30514,
       maskMove797)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), mark83, mark90, template355, [
       (EN.Certificate.SharedKeys.v26288, maskMove230), (EN.Certificate.SharedKeys.v30548,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), mark83, mark91, template355, [
       (EN.Certificate.SharedKeys.v26301, maskMove230), (EN.Certificate.SharedKeys.v30556,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 92), mark83, mark92, template355, [
       (EN.Certificate.SharedKeys.v26290, maskMove229), (EN.Certificate.SharedKeys.v30529,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), mark83, mark93, template355, [
       (EN.Certificate.SharedKeys.v26310, maskMove229), (EN.Certificate.SharedKeys.v30583,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), mark83, mark94, template355, [
       (EN.Certificate.SharedKeys.v26305, maskMove230), (EN.Certificate.SharedKeys.v30581,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 95), mark83, mark95, template355, [
       (EN.Certificate.SharedKeys.v26314, maskMove230), (EN.Certificate.SharedKeys.v30574,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 96), mark83, mark96, template355, [
       (EN.Certificate.SharedKeys.v26308, maskMove230), (EN.Certificate.SharedKeys.v30569,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 97), mark83, mark97, template356, [
       (EN.Certificate.SharedKeys.v26991, maskMove239), (EN.Certificate.SharedKeys.v30989,
       maskMove810)]⟩,
     ⟨(blockIndex 83), (blockIndex 98), mark83, mark98, template356, [
       (EN.Certificate.SharedKeys.v26997, maskMove239), (EN.Certificate.SharedKeys.v30995,
       maskMove810)]⟩,
     ⟨(blockIndex 83), (blockIndex 99), mark83, mark99, template356, [
       (EN.Certificate.SharedKeys.v27008, maskMove239), (EN.Certificate.SharedKeys.v31015,
       maskMove810)]⟩,
     ⟨(blockIndex 83), (blockIndex 100), mark83, mark100, template356, [
       (EN.Certificate.SharedKeys.v27003, maskMove239), (EN.Certificate.SharedKeys.v31012,
       maskMove810)]⟩,
     ⟨(blockIndex 83), (blockIndex 101), mark83, mark101, template356, [
       (EN.Certificate.SharedKeys.v27004, maskMove240), (EN.Certificate.SharedKeys.v31000,
       maskMove810)]⟩,
     ⟨(blockIndex 83), (blockIndex 102), mark83, mark102, template356, [
       (EN.Certificate.SharedKeys.v27013, maskMove239), (EN.Certificate.SharedKeys.v31015,
       maskMove811)]⟩,
     ⟨(blockIndex 83), (blockIndex 103), mark83, mark103, template356, [
       (EN.Certificate.SharedKeys.v27011, maskMove239), (EN.Certificate.SharedKeys.v31012,
       maskMove811)]⟩,
     ⟨(blockIndex 83), (blockIndex 104), mark83, mark104, template357, [
       (EN.Certificate.SharedKeys.v27081, maskMove242), (EN.Certificate.SharedKeys.v31049,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 105), mark83, mark105, template357, [
       (EN.Certificate.SharedKeys.v27089, maskMove242), (EN.Certificate.SharedKeys.v31058,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 106), mark83, mark106, template357, [
       (EN.Certificate.SharedKeys.v27062, maskMove242), (EN.Certificate.SharedKeys.v31028,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 107), mark83, mark107, template357, [
       (EN.Certificate.SharedKeys.v27111, maskMove242), (EN.Certificate.SharedKeys.v31093,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 108), mark83, mark108, template357, [
       (EN.Certificate.SharedKeys.v27102, maskMove242), (EN.Certificate.SharedKeys.v31091,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 109), mark83, mark109, template357, [
       (EN.Certificate.SharedKeys.v27096, maskMove242), (EN.Certificate.SharedKeys.v31066,
       maskMove814)]⟩] (by checked_rfl)

end Representatives9568

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9600


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 110), mark83, mark110, template357, [
      (EN.Certificate.SharedKeys.v27116, maskMove242), (EN.Certificate.SharedKeys.v31084,
      maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 111), mark83, mark111, template357, [
       (EN.Certificate.SharedKeys.v27114, maskMove242), (EN.Certificate.SharedKeys.v31079,
       maskMove814)]⟩,
     ⟨(blockIndex 83), (blockIndex 139), mark83, mark139, template358, [
       (EN.Certificate.SharedKeys.v25391, maskMove350), (EN.Certificate.SharedKeys.v29038,
       maskMove927)]⟩,
     ⟨(blockIndex 83), (blockIndex 140), mark83, mark140, template359, [
       (EN.Certificate.SharedKeys.v32141, maskMove364), (EN.Certificate.SharedKeys.v33102,
       maskMove942)]⟩,
     ⟨(blockIndex 83), (blockIndex 141), mark83, mark141, template359, [
       (EN.Certificate.SharedKeys.v32147, maskMove363), (EN.Certificate.SharedKeys.v33108,
       maskMove942)]⟩,
     ⟨(blockIndex 83), (blockIndex 142), mark83, mark142, template359, [
       (EN.Certificate.SharedKeys.v32134, maskMove364), (EN.Certificate.SharedKeys.v33117,
       maskMove942)]⟩,
     ⟨(blockIndex 83), (blockIndex 143), mark83, mark143, template359, [
       (EN.Certificate.SharedKeys.v32154, maskMove364), (EN.Certificate.SharedKeys.v33115,
       maskMove942)]⟩,
     ⟨(blockIndex 83), (blockIndex 144), mark83, mark144, template359, [
       (EN.Certificate.SharedKeys.v32146, maskMove364), (EN.Certificate.SharedKeys.v33102,
       maskMove943)]⟩,
     ⟨(blockIndex 83), (blockIndex 145), mark83, mark145, template359, [
       (EN.Certificate.SharedKeys.v32150, maskMove364), (EN.Certificate.SharedKeys.v33108,
       maskMove943)]⟩,
     ⟨(blockIndex 83), (blockIndex 146), mark83, mark146, template360, [
       (EN.Certificate.SharedKeys.v32181, maskMove369), (EN.Certificate.SharedKeys.v33144,
       maskMove945)]⟩,
     ⟨(blockIndex 83), (blockIndex 147), mark83, mark147, template360, [
       (EN.Certificate.SharedKeys.v32188, maskMove369), (EN.Certificate.SharedKeys.v33150,
       maskMove945)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), mark83, mark148, template360, [
       (EN.Certificate.SharedKeys.v32164, maskMove369), (EN.Certificate.SharedKeys.v33126,
       maskMove945)]⟩,
     ⟨(blockIndex 83), (blockIndex 149), mark83, mark149, template360, [
       (EN.Certificate.SharedKeys.v32208, maskMove369), (EN.Certificate.SharedKeys.v33159,
       maskMove945)]⟩,
     ⟨(blockIndex 83), (blockIndex 150), mark83, mark150, template360, [
       (EN.Certificate.SharedKeys.v32206, maskMove369), (EN.Certificate.SharedKeys.v33157,
       maskMove945)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), mark83, mark151, template360, [
       (EN.Certificate.SharedKeys.v32194, maskMove369), (EN.Certificate.SharedKeys.v33144,
       maskMove946)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), mark83, mark152, template360, [
       (EN.Certificate.SharedKeys.v32199, maskMove369), (EN.Certificate.SharedKeys.v33150,
       maskMove946)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), mark83, mark153, template361, [
       (EN.Certificate.SharedKeys.v32605, maskMove379), (EN.Certificate.SharedKeys.v33211,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), mark83, mark154, template361, [
       (EN.Certificate.SharedKeys.v32613, maskMove379), (EN.Certificate.SharedKeys.v33216,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), mark83, mark155, template361, [
       (EN.Certificate.SharedKeys.v32640, maskMove379), (EN.Certificate.SharedKeys.v33225,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), mark83, mark156, template361, [
       (EN.Certificate.SharedKeys.v32638, maskMove379), (EN.Certificate.SharedKeys.v33223,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), mark83, mark157, template361, [
       (EN.Certificate.SharedKeys.v32620, maskMove379), (EN.Certificate.SharedKeys.v33171,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), mark83, mark158, template361, [
       (EN.Certificate.SharedKeys.v32626, maskMove379), (EN.Certificate.SharedKeys.v33190,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), mark83, mark159, template361, [
       (EN.Certificate.SharedKeys.v32631, maskMove379), (EN.Certificate.SharedKeys.v33198,
       maskMove953)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), mark83, mark160, template362, [
       (EN.Certificate.SharedKeys.v32671, maskMove382), (EN.Certificate.SharedKeys.v33289,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), mark83, mark161, template362, [
       (EN.Certificate.SharedKeys.v32679, maskMove382), (EN.Certificate.SharedKeys.v33294,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 162), mark83, mark162, template362, [
       (EN.Certificate.SharedKeys.v32652, maskMove382), (EN.Certificate.SharedKeys.v33238,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), mark83, mark163, template362, [
       (EN.Certificate.SharedKeys.v32706, maskMove382), (EN.Certificate.SharedKeys.v33303,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), mark83, mark164, template362, [
       (EN.Certificate.SharedKeys.v32704, maskMove382), (EN.Certificate.SharedKeys.v33301,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 165), mark83, mark165, template362, [
       (EN.Certificate.SharedKeys.v32686, maskMove382), (EN.Certificate.SharedKeys.v33249,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 166), mark83, mark166, template362, [
       (EN.Certificate.SharedKeys.v32692, maskMove382), (EN.Certificate.SharedKeys.v33268,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 167), mark83, mark167, template362, [
       (EN.Certificate.SharedKeys.v32697, maskMove382), (EN.Certificate.SharedKeys.v33276,
       maskMove955)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), mark83, mark168, template363, [
       (EN.Certificate.SharedKeys.v28456, maskMove499), (EN.Certificate.SharedKeys.v31390,
       maskMove1073)]⟩] (by checked_rfl)

end Representatives9600

namespace Representatives9632


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 169), mark83, mark169, template363, [
      (EN.Certificate.SharedKeys.v28449, maskMove499), (EN.Certificate.SharedKeys.v31390,
      maskMove1072)]⟩,
     ⟨(blockIndex 83), (blockIndex 170), mark83, mark170, template363, [
       (EN.Certificate.SharedKeys.v28471, maskMove499), (EN.Certificate.SharedKeys.v31405,
       maskMove1072)]⟩,
     ⟨(blockIndex 83), (blockIndex 171), mark83, mark171, template363, [
       (EN.Certificate.SharedKeys.v28462, maskMove499), (EN.Certificate.SharedKeys.v31402,
       maskMove1072)]⟩,
     ⟨(blockIndex 83), (blockIndex 172), mark83, mark172, template363, [
       (EN.Certificate.SharedKeys.v28474, maskMove499), (EN.Certificate.SharedKeys.v31402,
       maskMove1073)]⟩,
     ⟨(blockIndex 83), (blockIndex 173), mark83, mark173, template363, [
       (EN.Certificate.SharedKeys.v28476, maskMove499), (EN.Certificate.SharedKeys.v31405,
       maskMove1073)]⟩,
     ⟨(blockIndex 83), (blockIndex 174), mark83, mark174, template364, [
       (EN.Certificate.SharedKeys.v28566, maskMove502), (EN.Certificate.SharedKeys.v31436,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 175), mark83, mark175, template364, [
       (EN.Certificate.SharedKeys.v28559, maskMove502), (EN.Certificate.SharedKeys.v31444,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 176), mark83, mark176, template364, [
       (EN.Certificate.SharedKeys.v28542, maskMove502), (EN.Certificate.SharedKeys.v31417,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 177), mark83, mark177, template364, [
       (EN.Certificate.SharedKeys.v28581, maskMove502), (EN.Certificate.SharedKeys.v31471,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 178), mark83, mark178, template364, [
       (EN.Certificate.SharedKeys.v28572, maskMove502), (EN.Certificate.SharedKeys.v31469,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 179), mark83, mark179, template364, [
       (EN.Certificate.SharedKeys.v28584, maskMove502), (EN.Certificate.SharedKeys.v31457,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 180), mark83, mark180, template364, [
       (EN.Certificate.SharedKeys.v28586, maskMove502), (EN.Certificate.SharedKeys.v31462,
       maskMove1076)]⟩,
     ⟨(blockIndex 83), (blockIndex 181), mark83, mark181, template365, [
       (EN.Certificate.SharedKeys.v29108, maskMove515), (EN.Certificate.SharedKeys.v31747,
       maskMove1086)]⟩,
     ⟨(blockIndex 83), (blockIndex 182), mark83, mark182, template365, [
       (EN.Certificate.SharedKeys.v29100, maskMove515), (EN.Certificate.SharedKeys.v31747,
       maskMove1085)]⟩,
     ⟨(blockIndex 83), (blockIndex 183), mark83, mark183, template365, [
       (EN.Certificate.SharedKeys.v29130, maskMove515), (EN.Certificate.SharedKeys.v31767,
       maskMove1085)]⟩,
     ⟨(blockIndex 83), (blockIndex 184), mark83, mark184, template365, [
       (EN.Certificate.SharedKeys.v29121, maskMove515), (EN.Certificate.SharedKeys.v31764,
       maskMove1085)]⟩,
     ⟨(blockIndex 83), (blockIndex 185), mark83, mark185, template365, [
       (EN.Certificate.SharedKeys.v29115, maskMove515), (EN.Certificate.SharedKeys.v31752,
       maskMove1085)]⟩,
     ⟨(blockIndex 83), (blockIndex 186), mark83, mark186, template365, [
       (EN.Certificate.SharedKeys.v29133, maskMove515), (EN.Certificate.SharedKeys.v31764,
       maskMove1086)]⟩,
     ⟨(blockIndex 83), (blockIndex 187), mark83, mark187, template365, [
       (EN.Certificate.SharedKeys.v29135, maskMove515), (EN.Certificate.SharedKeys.v31767,
       maskMove1086)]⟩,
     ⟨(blockIndex 83), (blockIndex 188), mark83, mark188, template366, [
       (EN.Certificate.SharedKeys.v29240, maskMove517), (EN.Certificate.SharedKeys.v31801,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 189), mark83, mark189, template366, [
       (EN.Certificate.SharedKeys.v29232, maskMove517), (EN.Certificate.SharedKeys.v31810,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 190), mark83, mark190, template366, [
       (EN.Certificate.SharedKeys.v29213, maskMove517), (EN.Certificate.SharedKeys.v31780,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 191), mark83, mark191, template366, [
       (EN.Certificate.SharedKeys.v29262, maskMove517), (EN.Certificate.SharedKeys.v31845,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 192), mark83, mark192, template366, [
       (EN.Certificate.SharedKeys.v29253, maskMove517), (EN.Certificate.SharedKeys.v31843,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 193), mark83, mark193, template366, [
       (EN.Certificate.SharedKeys.v29247, maskMove517), (EN.Certificate.SharedKeys.v31818,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 194), mark83, mark194, template366, [
       (EN.Certificate.SharedKeys.v29265, maskMove517), (EN.Certificate.SharedKeys.v31831,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 195), mark83, mark195, template366, [
       (EN.Certificate.SharedKeys.v29267, maskMove517), (EN.Certificate.SharedKeys.v31836,
       maskMove1089)]⟩,
     ⟨(blockIndex 83), (blockIndex 196), mark83, mark196, template367, [
       (EN.Certificate.SharedKeys.v33322, maskMove563), (EN.Certificate.SharedKeys.v33568,
       maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 197), mark83, mark197, template367, [
       (EN.Certificate.SharedKeys.v33328, maskMove563), (EN.Certificate.SharedKeys.v33573,
       maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 198), mark83, mark198, template367, [
       (EN.Certificate.SharedKeys.v33334, maskMove563), (EN.Certificate.SharedKeys.v33582,
       maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 199), mark83, mark199, template367, [
       (EN.Certificate.SharedKeys.v33332, maskMove563), (EN.Certificate.SharedKeys.v33580,
       maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 200), mark83, mark200, template367, [
       (EN.Certificate.SharedKeys.v33322, maskMove564), (EN.Certificate.SharedKeys.v33547,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives9632

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9664


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 201), mark83, mark201, template367, [
      (EN.Certificate.SharedKeys.v33314, maskMove564), (EN.Certificate.SharedKeys.v33538,
      maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 202), mark83, mark202, template367, [
       (EN.Certificate.SharedKeys.v33328, maskMove564), (EN.Certificate.SharedKeys.v33555,
       maskMove1123)]⟩,
     ⟨(blockIndex 83), (blockIndex 203), mark83, mark203, template368, [
       (EN.Certificate.SharedKeys.v33360, maskMove566), (EN.Certificate.SharedKeys.v33646,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 204), mark83, mark204, template368, [
       (EN.Certificate.SharedKeys.v33366, maskMove566), (EN.Certificate.SharedKeys.v33651,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 205), mark83, mark205, template368, [
       (EN.Certificate.SharedKeys.v33342, maskMove566), (EN.Certificate.SharedKeys.v33595,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 206), mark83, mark206, template368, [
       (EN.Certificate.SharedKeys.v33372, maskMove566), (EN.Certificate.SharedKeys.v33660,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 207), mark83, mark207, template368, [
       (EN.Certificate.SharedKeys.v33370, maskMove566), (EN.Certificate.SharedKeys.v33658,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 208), mark83, mark208, template368, [
       (EN.Certificate.SharedKeys.v33360, maskMove567), (EN.Certificate.SharedKeys.v33625,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 209), mark83, mark209, template368, [
       (EN.Certificate.SharedKeys.v33352, maskMove567), (EN.Certificate.SharedKeys.v33616,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 210), mark83, mark210, template368, [
       (EN.Certificate.SharedKeys.v33366, maskMove567), (EN.Certificate.SharedKeys.v33633,
       maskMove1126)]⟩,
     ⟨(blockIndex 83), (blockIndex 211), mark83, mark211, template369, [
       (EN.Certificate.SharedKeys.v33424, maskMove573), (EN.Certificate.SharedKeys.v33724,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 212), mark83, mark212, template369, [
       (EN.Certificate.SharedKeys.v33429, maskMove573), (EN.Certificate.SharedKeys.v33729,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 213), mark83, mark213, template369, [
       (EN.Certificate.SharedKeys.v33438, maskMove573), (EN.Certificate.SharedKeys.v33738,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 214), mark83, mark214, template369, [
       (EN.Certificate.SharedKeys.v33436, maskMove573), (EN.Certificate.SharedKeys.v33736,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 215), mark83, mark215, template369, [
       (EN.Certificate.SharedKeys.v33384, maskMove573), (EN.Certificate.SharedKeys.v33673,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 216), mark83, mark216, template369, [
       (EN.Certificate.SharedKeys.v33403, maskMove573), (EN.Certificate.SharedKeys.v33703,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 217), mark83, mark217, template369, [
       (EN.Certificate.SharedKeys.v33394, maskMove573), (EN.Certificate.SharedKeys.v33694,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 218), mark83, mark218, template369, [
       (EN.Certificate.SharedKeys.v33411, maskMove573), (EN.Certificate.SharedKeys.v33711,
       maskMove1136)]⟩,
     ⟨(blockIndex 83), (blockIndex 219), mark83, mark219, template370, [
       (EN.Certificate.SharedKeys.v33502, maskMove575), (EN.Certificate.SharedKeys.v33815,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 220), mark83, mark220, template370, [
       (EN.Certificate.SharedKeys.v33507, maskMove575), (EN.Certificate.SharedKeys.v33820,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 221), mark83, mark221, template370, [
       (EN.Certificate.SharedKeys.v33451, maskMove575), (EN.Certificate.SharedKeys.v33752,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 222), mark83, mark222, template370, [
       (EN.Certificate.SharedKeys.v33516, maskMove575), (EN.Certificate.SharedKeys.v33829,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 223), mark83, mark223, template370, [
       (EN.Certificate.SharedKeys.v33514, maskMove575), (EN.Certificate.SharedKeys.v33827,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 224), mark83, mark224, template370, [
       (EN.Certificate.SharedKeys.v33462, maskMove575), (EN.Certificate.SharedKeys.v33764,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 225), mark83, mark225, template370, [
       (EN.Certificate.SharedKeys.v33481, maskMove575), (EN.Certificate.SharedKeys.v33794,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 226), mark83, mark226, template370, [
       (EN.Certificate.SharedKeys.v33472, maskMove575), (EN.Certificate.SharedKeys.v33785,
       maskMove1139)]⟩,
     ⟨(blockIndex 83), (blockIndex 227), mark83, mark227, template370, [
       (EN.Certificate.SharedKeys.v33489, maskMove575), (EN.Certificate.SharedKeys.v33802,
       maskMove1139)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), mark84, mark84, template371, [
       (EN.Certificate.SharedKeys.v17452, maskMove243), (EN.Certificate.SharedKeys.v25055,
       maskMove815)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), mark84, mark85, template371, [
       (EN.Certificate.SharedKeys.v17455, maskMove243), (EN.Certificate.SharedKeys.v25060,
       maskMove815)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), mark84, mark86, template371, [
       (EN.Certificate.SharedKeys.v17453, maskMove243), (EN.Certificate.SharedKeys.v25057,
       maskMove815)]⟩,
     ⟨(blockIndex 84), (blockIndex 87), mark84, mark87, template371, [
       (EN.Certificate.SharedKeys.v17454, maskMove243), (EN.Certificate.SharedKeys.v25059,
       maskMove815)]⟩,
     ⟨(blockIndex 84), (blockIndex 88), mark84, mark88, template371, [
       (EN.Certificate.SharedKeys.v17453, maskMove245), (EN.Certificate.SharedKeys.v25056,
       maskMove816)]⟩] (by checked_rfl)

end Representatives9664

namespace Representatives9696


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 89), mark84, mark89, template371, [
      (EN.Certificate.SharedKeys.v17454, maskMove245), (EN.Certificate.SharedKeys.v25058,
      maskMove816)]⟩,
     ⟨(blockIndex 84), (blockIndex 90), mark84, mark90, template372, [
       (EN.Certificate.SharedKeys.v20033, maskMove248), (EN.Certificate.SharedKeys.v28135,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 91), mark84, mark91, template372, [
       (EN.Certificate.SharedKeys.v20039, maskMove248), (EN.Certificate.SharedKeys.v28143,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 92), mark84, mark92, template372, [
       (EN.Certificate.SharedKeys.v20038, maskMove248), (EN.Certificate.SharedKeys.v28142,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 93), mark84, mark93, template372, [
       (EN.Certificate.SharedKeys.v20035, maskMove248), (EN.Certificate.SharedKeys.v28138,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 94), mark84, mark94, template372, [
       (EN.Certificate.SharedKeys.v20037, maskMove248), (EN.Certificate.SharedKeys.v28141,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 95), mark84, mark95, template372, [
       (EN.Certificate.SharedKeys.v20034, maskMove248), (EN.Certificate.SharedKeys.v28136,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 96), mark84, mark96, template372, [
       (EN.Certificate.SharedKeys.v20036, maskMove248), (EN.Certificate.SharedKeys.v28139,
       maskMove817)]⟩,
     ⟨(blockIndex 84), (blockIndex 97), mark84, mark97, template373, [
       (EN.Certificate.SharedKeys.v25055, maskMove252), (EN.Certificate.SharedKeys.v34723,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 98), mark84, mark98, template373, [
       (EN.Certificate.SharedKeys.v25060, maskMove252), (EN.Certificate.SharedKeys.v34728,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 99), mark84, mark99, template373, [
       (EN.Certificate.SharedKeys.v25056, maskMove252), (EN.Certificate.SharedKeys.v34724,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 100), mark84, mark100, template373, [
       (EN.Certificate.SharedKeys.v25058, maskMove252), (EN.Certificate.SharedKeys.v34727,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 101), mark84, mark101, template373, [
       (EN.Certificate.SharedKeys.v25061, maskMove252), (EN.Certificate.SharedKeys.v34726,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 102), mark84, mark102, template373, [
       (EN.Certificate.SharedKeys.v25056, maskMove253), (EN.Certificate.SharedKeys.v34717,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 103), mark84, mark103, template373, [
       (EN.Certificate.SharedKeys.v25058, maskMove253), (EN.Certificate.SharedKeys.v34725,
       maskMove820)]⟩,
     ⟨(blockIndex 84), (blockIndex 104), mark84, mark104, template374, [
       (EN.Certificate.SharedKeys.v28135, maskMove256), (EN.Certificate.SharedKeys.v34892,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 105), mark84, mark105, template374, [
       (EN.Certificate.SharedKeys.v28143, maskMove256), (EN.Certificate.SharedKeys.v34895,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 106), mark84, mark106, template374, [
       (EN.Certificate.SharedKeys.v28142, maskMove256), (EN.Certificate.SharedKeys.v34880,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 107), mark84, mark107, template374, [
       (EN.Certificate.SharedKeys.v28137, maskMove256), (EN.Certificate.SharedKeys.v34893,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 108), mark84, mark108, template374, [
       (EN.Certificate.SharedKeys.v28140, maskMove256), (EN.Certificate.SharedKeys.v34894,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 109), mark84, mark109, template374, [
       (EN.Certificate.SharedKeys.v28144, maskMove256), (EN.Certificate.SharedKeys.v34886,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 110), mark84, mark110, template374, [
       (EN.Certificate.SharedKeys.v28136, maskMove256), (EN.Certificate.SharedKeys.v34867,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 111), mark84, mark111, template374, [
       (EN.Certificate.SharedKeys.v28139, maskMove256), (EN.Certificate.SharedKeys.v34874,
       maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 140), mark84, mark140, template375, [
       (EN.Certificate.SharedKeys.v19895, maskMove383), (EN.Certificate.SharedKeys.v27619,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 141), mark84, mark141, template375, [
       (EN.Certificate.SharedKeys.v19899, maskMove383), (EN.Certificate.SharedKeys.v27624,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 142), mark84, mark142, template375, [
       (EN.Certificate.SharedKeys.v19897, maskMove383), (EN.Certificate.SharedKeys.v27620,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 143), mark84, mark143, template375, [
       (EN.Certificate.SharedKeys.v19898, maskMove383), (EN.Certificate.SharedKeys.v27622,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 144), mark84, mark144, template375, [
       (EN.Certificate.SharedKeys.v19896, maskMove383), (EN.Certificate.SharedKeys.v27612,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 145), mark84, mark145, template375, [
       (EN.Certificate.SharedKeys.v19900, maskMove383), (EN.Certificate.SharedKeys.v27623,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 146), mark84, mark146, template376, [
       (EN.Certificate.SharedKeys.v23526, maskMove389), (EN.Certificate.SharedKeys.v32220,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 147), mark84, mark147, template376, [
       (EN.Certificate.SharedKeys.v23531, maskMove389), (EN.Certificate.SharedKeys.v32228,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 148), mark84, mark148, template376, [
       (EN.Certificate.SharedKeys.v23530, maskMove389), (EN.Certificate.SharedKeys.v32225,
       maskMove958)]⟩] (by checked_rfl)

end Representatives9696

end EN.Certificate.ReplayFlagActions.Block325
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9728


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 149), mark84, mark149, template376, [
      (EN.Certificate.SharedKeys.v23528, maskMove389), (EN.Certificate.SharedKeys.v32222,
      maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 150), mark84, mark150, template376, [
       (EN.Certificate.SharedKeys.v23529, maskMove389), (EN.Certificate.SharedKeys.v32224,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), mark84, mark151, template376, [
       (EN.Certificate.SharedKeys.v23527, maskMove389), (EN.Certificate.SharedKeys.v32211,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 152), mark84, mark152, template376, [
       (EN.Certificate.SharedKeys.v23532, maskMove389), (EN.Certificate.SharedKeys.v32226,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), mark84, mark153, template377, [
       (EN.Certificate.SharedKeys.v27619, maskMove399), (EN.Certificate.SharedKeys.v34910,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 154), mark84, mark154, template377, [
       (EN.Certificate.SharedKeys.v27624, maskMove399), (EN.Certificate.SharedKeys.v34915,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 155), mark84, mark155, template377, [
       (EN.Certificate.SharedKeys.v27613, maskMove400), (EN.Certificate.SharedKeys.v34911,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), mark84, mark156, template377, [
       (EN.Certificate.SharedKeys.v27621, maskMove399), (EN.Certificate.SharedKeys.v34914,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), mark84, mark157, template377, [
       (EN.Certificate.SharedKeys.v27625, maskMove399), (EN.Certificate.SharedKeys.v34913,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 158), mark84, mark158, template377, [
       (EN.Certificate.SharedKeys.v27612, maskMove399), (EN.Certificate.SharedKeys.v34906,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 159), mark84, mark159, template377, [
       (EN.Certificate.SharedKeys.v27623, maskMove399), (EN.Certificate.SharedKeys.v34912,
       maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), mark84, mark160, template378, [
       (EN.Certificate.SharedKeys.v32220, maskMove405), (EN.Certificate.SharedKeys.v35032,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), mark84, mark161, template378, [
       (EN.Certificate.SharedKeys.v32228, maskMove405), (EN.Certificate.SharedKeys.v35035,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 162), mark84, mark162, template378, [
       (EN.Certificate.SharedKeys.v32225, maskMove405), (EN.Certificate.SharedKeys.v35014,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 163), mark84, mark163, template378, [
       (EN.Certificate.SharedKeys.v32221, maskMove405), (EN.Certificate.SharedKeys.v35033,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), mark84, mark164, template378, [
       (EN.Certificate.SharedKeys.v32223, maskMove405), (EN.Certificate.SharedKeys.v35034,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 165), mark84, mark165, template378, [
       (EN.Certificate.SharedKeys.v32227, maskMove405), (EN.Certificate.SharedKeys.v35026,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 166), mark84, mark166, template378, [
       (EN.Certificate.SharedKeys.v32211, maskMove405), (EN.Certificate.SharedKeys.v35007,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 167), mark84, mark167, template378, [
       (EN.Certificate.SharedKeys.v32226, maskMove405), (EN.Certificate.SharedKeys.v35020,
       maskMove971)]⟩,
     ⟨(blockIndex 84), (blockIndex 168), mark84, mark168, template379, [
       (EN.Certificate.SharedKeys.v20103, maskMove520), (EN.Certificate.SharedKeys.v28442,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 169), mark84, mark169, template379, [
       (EN.Certificate.SharedKeys.v20108, maskMove520), (EN.Certificate.SharedKeys.v28448,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 170), mark84, mark170, template379, [
       (EN.Certificate.SharedKeys.v20104, maskMove520), (EN.Certificate.SharedKeys.v28443,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 171), mark84, mark171, template379, [
       (EN.Certificate.SharedKeys.v20106, maskMove520), (EN.Certificate.SharedKeys.v28446,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 172), mark84, mark172, template379, [
       (EN.Certificate.SharedKeys.v20105, maskMove520), (EN.Certificate.SharedKeys.v28444,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 173), mark84, mark173, template379, [
       (EN.Certificate.SharedKeys.v20107, maskMove520), (EN.Certificate.SharedKeys.v28447,
       maskMove1090)]⟩,
     ⟨(blockIndex 84), (blockIndex 174), mark84, mark174, template380, [
       (EN.Certificate.SharedKeys.v23648, maskMove525), (EN.Certificate.SharedKeys.v32587,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 175), mark84, mark175, template380, [
       (EN.Certificate.SharedKeys.v23654, maskMove525), (EN.Certificate.SharedKeys.v32596,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 176), mark84, mark176, template380, [
       (EN.Certificate.SharedKeys.v23652, maskMove525), (EN.Certificate.SharedKeys.v32593,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 177), mark84, mark177, template380, [
       (EN.Certificate.SharedKeys.v23649, maskMove525), (EN.Certificate.SharedKeys.v32589,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 178), mark84, mark178, template380, [
       (EN.Certificate.SharedKeys.v23651, maskMove525), (EN.Certificate.SharedKeys.v32592,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 179), mark84, mark179, template380, [
       (EN.Certificate.SharedKeys.v23650, maskMove525), (EN.Certificate.SharedKeys.v32590,
       maskMove1095)]⟩,
     ⟨(blockIndex 84), (blockIndex 180), mark84, mark180, template380, [
       (EN.Certificate.SharedKeys.v23653, maskMove525), (EN.Certificate.SharedKeys.v32594,
       maskMove1095)]⟩] (by checked_rfl)

end Representatives9728

namespace Representatives9760


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 181), mark84, mark181, template381, [
      (EN.Certificate.SharedKeys.v28442, maskMove539), (EN.Certificate.SharedKeys.v34948,
      maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 182), mark84, mark182, template381, [
       (EN.Certificate.SharedKeys.v28448, maskMove539), (EN.Certificate.SharedKeys.v34951,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 183), mark84, mark183, template381, [
       (EN.Certificate.SharedKeys.v28434, maskMove539), (EN.Certificate.SharedKeys.v34949,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 184), mark84, mark184, template381, [
       (EN.Certificate.SharedKeys.v28445, maskMove539), (EN.Certificate.SharedKeys.v34950,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 185), mark84, mark185, template381, [
       (EN.Certificate.SharedKeys.v28449, maskMove539), (EN.Certificate.SharedKeys.v34942,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 186), mark84, mark186, template381, [
       (EN.Certificate.SharedKeys.v28444, maskMove539), (EN.Certificate.SharedKeys.v34930,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 187), mark84, mark187, template381, [
       (EN.Certificate.SharedKeys.v28447, maskMove539), (EN.Certificate.SharedKeys.v34936,
       maskMove1105)]⟩,
     ⟨(blockIndex 84), (blockIndex 188), mark84, mark188, template382, [
       (EN.Certificate.SharedKeys.v32587, maskMove544), (EN.Certificate.SharedKeys.v35074,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 189), mark84, mark189, template382, [
       (EN.Certificate.SharedKeys.v32596, maskMove544), (EN.Certificate.SharedKeys.v35077,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 190), mark84, mark190, template382, [
       (EN.Certificate.SharedKeys.v32593, maskMove544), (EN.Certificate.SharedKeys.v35056,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 191), mark84, mark191, template382, [
       (EN.Certificate.SharedKeys.v32588, maskMove544), (EN.Certificate.SharedKeys.v35075,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 192), mark84, mark192, template382, [
       (EN.Certificate.SharedKeys.v32591, maskMove544), (EN.Certificate.SharedKeys.v35076,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 193), mark84, mark193, template382, [
       (EN.Certificate.SharedKeys.v32595, maskMove544), (EN.Certificate.SharedKeys.v35068,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 194), mark84, mark194, template382, [
       (EN.Certificate.SharedKeys.v32590, maskMove544), (EN.Certificate.SharedKeys.v35049,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 195), mark84, mark195, template382, [
       (EN.Certificate.SharedKeys.v32594, maskMove544), (EN.Certificate.SharedKeys.v35062,
       maskMove1108)]⟩,
     ⟨(blockIndex 84), (blockIndex 196), mark84, mark196, template383, [
       (EN.Certificate.SharedKeys.v20212, maskMove576), (EN.Certificate.SharedKeys.v28673,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 197), mark84, mark197, template383, [
       (EN.Certificate.SharedKeys.v20217, maskMove576), (EN.Certificate.SharedKeys.v28679,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 198), mark84, mark198, template383, [
       (EN.Certificate.SharedKeys.v20213, maskMove576), (EN.Certificate.SharedKeys.v28674,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 199), mark84, mark199, template383, [
       (EN.Certificate.SharedKeys.v20215, maskMove576), (EN.Certificate.SharedKeys.v28677,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 200), mark84, mark200, template383, [
       (EN.Certificate.SharedKeys.v20206, maskMove576), (EN.Certificate.SharedKeys.v28656,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 201), mark84, mark201, template383, [
       (EN.Certificate.SharedKeys.v20214, maskMove576), (EN.Certificate.SharedKeys.v28675,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 202), mark84, mark202, template383, [
       (EN.Certificate.SharedKeys.v20216, maskMove576), (EN.Certificate.SharedKeys.v28678,
       maskMove1140)]⟩,
     ⟨(blockIndex 84), (blockIndex 203), mark84, mark203, template384, [
       (EN.Certificate.SharedKeys.v23697, maskMove579), (EN.Certificate.SharedKeys.v32719,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 204), mark84, mark204, template384, [
       (EN.Certificate.SharedKeys.v23703, maskMove579), (EN.Certificate.SharedKeys.v32728,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 205), mark84, mark205, template384, [
       (EN.Certificate.SharedKeys.v23701, maskMove579), (EN.Certificate.SharedKeys.v32725,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 206), mark84, mark206, template384, [
       (EN.Certificate.SharedKeys.v23698, maskMove579), (EN.Certificate.SharedKeys.v32721,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 207), mark84, mark207, template384, [
       (EN.Certificate.SharedKeys.v23700, maskMove579), (EN.Certificate.SharedKeys.v32724,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 208), mark84, mark208, template384, [
       (EN.Certificate.SharedKeys.v23690, maskMove579), (EN.Certificate.SharedKeys.v32709,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 209), mark84, mark209, template384, [
       (EN.Certificate.SharedKeys.v23699, maskMove579), (EN.Certificate.SharedKeys.v32722,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 210), mark84, mark210, template384, [
       (EN.Certificate.SharedKeys.v23702, maskMove579), (EN.Certificate.SharedKeys.v32726,
       maskMove1143)]⟩,
     ⟨(blockIndex 84), (blockIndex 211), mark84, mark211, template385, [
       (EN.Certificate.SharedKeys.v28673, maskMove588), (EN.Certificate.SharedKeys.v34990,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 212), mark84, mark212, template385, [
       (EN.Certificate.SharedKeys.v28679, maskMove588), (EN.Certificate.SharedKeys.v34993,
       maskMove1150)]⟩] (by checked_rfl)

end Representatives9760

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9792


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 213), mark84, mark213, template385, [
      (EN.Certificate.SharedKeys.v28665, maskMove588), (EN.Certificate.SharedKeys.v34991,
      maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 214), mark84, mark214, template385, [
       (EN.Certificate.SharedKeys.v28676, maskMove588), (EN.Certificate.SharedKeys.v34992,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 215), mark84, mark215, template385, [
       (EN.Certificate.SharedKeys.v28680, maskMove588), (EN.Certificate.SharedKeys.v34984,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 216), mark84, mark216, template385, [
       (EN.Certificate.SharedKeys.v28656, maskMove588), (EN.Certificate.SharedKeys.v34965,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 217), mark84, mark217, template385, [
       (EN.Certificate.SharedKeys.v28675, maskMove588), (EN.Certificate.SharedKeys.v34972,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 218), mark84, mark218, template385, [
       (EN.Certificate.SharedKeys.v28678, maskMove588), (EN.Certificate.SharedKeys.v34978,
       maskMove1150)]⟩,
     ⟨(blockIndex 84), (blockIndex 219), mark84, mark219, template386, [
       (EN.Certificate.SharedKeys.v32719, maskMove590), (EN.Certificate.SharedKeys.v35125,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 220), mark84, mark220, template386, [
       (EN.Certificate.SharedKeys.v32728, maskMove590), (EN.Certificate.SharedKeys.v35128,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 221), mark84, mark221, template386, [
       (EN.Certificate.SharedKeys.v32725, maskMove590), (EN.Certificate.SharedKeys.v35107,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 222), mark84, mark222, template386, [
       (EN.Certificate.SharedKeys.v32720, maskMove590), (EN.Certificate.SharedKeys.v35126,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 223), mark84, mark223, template386, [
       (EN.Certificate.SharedKeys.v32723, maskMove590), (EN.Certificate.SharedKeys.v35127,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 224), mark84, mark224, template386, [
       (EN.Certificate.SharedKeys.v32727, maskMove590), (EN.Certificate.SharedKeys.v35119,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 225), mark84, mark225, template386, [
       (EN.Certificate.SharedKeys.v32709, maskMove590), (EN.Certificate.SharedKeys.v35092,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 226), mark84, mark226, template386, [
       (EN.Certificate.SharedKeys.v32722, maskMove590), (EN.Certificate.SharedKeys.v35100,
       maskMove1154)]⟩,
     ⟨(blockIndex 84), (blockIndex 227), mark84, mark227, template386, [
       (EN.Certificate.SharedKeys.v32726, maskMove590), (EN.Certificate.SharedKeys.v35113,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), mark85, mark85, template371, [
       (EN.Certificate.SharedKeys.v17464, maskMove243), (EN.Certificate.SharedKeys.v25083,
       maskMove815)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), mark85, mark86, template371, [
       (EN.Certificate.SharedKeys.v17460, maskMove243), (EN.Certificate.SharedKeys.v25073,
       maskMove815)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), mark85, mark87, template371, [
       (EN.Certificate.SharedKeys.v17463, maskMove243), (EN.Certificate.SharedKeys.v25081,
       maskMove815)]⟩,
     ⟨(blockIndex 85), (blockIndex 88), mark85, mark88, template371, [
       (EN.Certificate.SharedKeys.v17460, maskMove245), (EN.Certificate.SharedKeys.v25068,
       maskMove816)]⟩,
     ⟨(blockIndex 85), (blockIndex 89), mark85, mark89, template371, [
       (EN.Certificate.SharedKeys.v17463, maskMove245), (EN.Certificate.SharedKeys.v25078,
       maskMove816)]⟩,
     ⟨(blockIndex 85), (blockIndex 90), mark85, mark90, template372, [
       (EN.Certificate.SharedKeys.v20039, maskMove248), (EN.Certificate.SharedKeys.v28143,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), mark85, mark91, template372, [
       (EN.Certificate.SharedKeys.v20063, maskMove248), (EN.Certificate.SharedKeys.v28187,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 92), mark85, mark92, template372, [
       (EN.Certificate.SharedKeys.v20062, maskMove248), (EN.Certificate.SharedKeys.v28185,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), mark85, mark93, template372, [
       (EN.Certificate.SharedKeys.v20052, maskMove248), (EN.Certificate.SharedKeys.v28167,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 94), mark85, mark94, template372, [
       (EN.Certificate.SharedKeys.v20060, maskMove248), (EN.Certificate.SharedKeys.v28182,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 95), mark85, mark95, template372, [
       (EN.Certificate.SharedKeys.v20045, maskMove248), (EN.Certificate.SharedKeys.v28152,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 96), mark85, mark96, template372, [
       (EN.Certificate.SharedKeys.v20056, maskMove248), (EN.Certificate.SharedKeys.v28173,
       maskMove817)]⟩,
     ⟨(blockIndex 85), (blockIndex 97), mark85, mark97, template373, [
       (EN.Certificate.SharedKeys.v25060, maskMove252), (EN.Certificate.SharedKeys.v34728,
       maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 98), mark85, mark98, template373, [
       (EN.Certificate.SharedKeys.v25083, maskMove252), (EN.Certificate.SharedKeys.v34749,
       maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 99), mark85, mark99, template373, [
       (EN.Certificate.SharedKeys.v25068, maskMove252), (EN.Certificate.SharedKeys.v34736,
       maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 100), mark85, mark100, template373, [
       (EN.Certificate.SharedKeys.v25078, maskMove252), (EN.Certificate.SharedKeys.v34748,
       maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 101), mark85, mark101, template373, [
       (EN.Certificate.SharedKeys.v25084, maskMove252), (EN.Certificate.SharedKeys.v34745,
       maskMove820)]⟩] (by checked_rfl)

end Representatives9792

namespace Representatives9824


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 102), mark85, mark102, template373, [
      (EN.Certificate.SharedKeys.v25068, maskMove253), (EN.Certificate.SharedKeys.v34722,
      maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 103), mark85, mark103, template373, [
       (EN.Certificate.SharedKeys.v25078, maskMove253), (EN.Certificate.SharedKeys.v34740,
       maskMove820)]⟩,
     ⟨(blockIndex 85), (blockIndex 104), mark85, mark104, template374, [
       (EN.Certificate.SharedKeys.v28143, maskMove256), (EN.Certificate.SharedKeys.v34895,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 105), mark85, mark105, template374, [
       (EN.Certificate.SharedKeys.v28187, maskMove256), (EN.Certificate.SharedKeys.v34904,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 106), mark85, mark106, template374, [
       (EN.Certificate.SharedKeys.v28185, maskMove256), (EN.Certificate.SharedKeys.v34883,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 107), mark85, mark107, template374, [
       (EN.Certificate.SharedKeys.v28160, maskMove256), (EN.Certificate.SharedKeys.v34900,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 108), mark85, mark108, template374, [
       (EN.Certificate.SharedKeys.v28178, maskMove256), (EN.Certificate.SharedKeys.v34903,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 109), mark85, mark109, template374, [
       (EN.Certificate.SharedKeys.v28188, maskMove256), (EN.Certificate.SharedKeys.v34891,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 110), mark85, mark110, template374, [
       (EN.Certificate.SharedKeys.v28152, maskMove256), (EN.Certificate.SharedKeys.v34870,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 111), mark85, mark111, template374, [
       (EN.Certificate.SharedKeys.v28173, maskMove256), (EN.Certificate.SharedKeys.v34877,
       maskMove824)]⟩,
     ⟨(blockIndex 85), (blockIndex 140), mark85, mark140, template375, [
       (EN.Certificate.SharedKeys.v19899, maskMove383), (EN.Certificate.SharedKeys.v27624,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 141), mark85, mark141, template375, [
       (EN.Certificate.SharedKeys.v19901, maskMove386), (EN.Certificate.SharedKeys.v27631,
       maskMove957)]⟩,
     ⟨(blockIndex 85), (blockIndex 143), mark85, mark143, template375, [
       (EN.Certificate.SharedKeys.v19903, maskMove383), (EN.Certificate.SharedKeys.v27632,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 144), mark85, mark144, template375, [
       (EN.Certificate.SharedKeys.v19900, maskMove384), (EN.Certificate.SharedKeys.v27617,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 145), mark85, mark145, template375, [
       (EN.Certificate.SharedKeys.v19902, maskMove386), (EN.Certificate.SharedKeys.v27627,
       maskMove957)]⟩,
     ⟨(blockIndex 85), (blockIndex 146), mark85, mark146, template376, [
       (EN.Certificate.SharedKeys.v23531, maskMove389), (EN.Certificate.SharedKeys.v32228,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 147), mark85, mark147, template376, [
       (EN.Certificate.SharedKeys.v23545, maskMove389), (EN.Certificate.SharedKeys.v32264,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 148), mark85, mark148, template376, [
       (EN.Certificate.SharedKeys.v23544, maskMove389), (EN.Certificate.SharedKeys.v32258,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 149), mark85, mark149, template376, [
       (EN.Certificate.SharedKeys.v23538, maskMove389), (EN.Certificate.SharedKeys.v32243,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 150), mark85, mark150, template376, [
       (EN.Certificate.SharedKeys.v23542, maskMove389), (EN.Certificate.SharedKeys.v32254,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), mark85, mark151, template376, [
       (EN.Certificate.SharedKeys.v23532, maskMove391), (EN.Certificate.SharedKeys.v32219,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 152), mark85, mark152, template376, [
       (EN.Certificate.SharedKeys.v23546, maskMove389), (EN.Certificate.SharedKeys.v32261,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), mark85, mark153, template377, [
       (EN.Certificate.SharedKeys.v27624, maskMove399), (EN.Certificate.SharedKeys.v34915,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 154), mark85, mark154, template377, [
       (EN.Certificate.SharedKeys.v27631, maskMove400), (EN.Certificate.SharedKeys.v34926,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 155), mark85, mark155, template377, [
       (EN.Certificate.SharedKeys.v27615, maskMove400), (EN.Certificate.SharedKeys.v34922,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), mark85, mark156, template377, [
       (EN.Certificate.SharedKeys.v27629, maskMove399), (EN.Certificate.SharedKeys.v34925,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), mark85, mark157, template377, [
       (EN.Certificate.SharedKeys.v27633, maskMove400), (EN.Certificate.SharedKeys.v34922,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), mark85, mark158, template377, [
       (EN.Certificate.SharedKeys.v27617, maskMove399), (EN.Certificate.SharedKeys.v34909,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), mark85, mark159, template377, [
       (EN.Certificate.SharedKeys.v27627, maskMove400), (EN.Certificate.SharedKeys.v34915,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 160), mark85, mark160, template378, [
       (EN.Certificate.SharedKeys.v32228, maskMove405), (EN.Certificate.SharedKeys.v35035,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), mark85, mark161, template378, [
       (EN.Certificate.SharedKeys.v32264, maskMove405), (EN.Certificate.SharedKeys.v35044,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 162), mark85, mark162, template378, [
       (EN.Certificate.SharedKeys.v32258, maskMove405), (EN.Certificate.SharedKeys.v35017,
       maskMove971)]⟩] (by checked_rfl)

end Representatives9824

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9856


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 163), mark85, mark163, template378, [
      (EN.Certificate.SharedKeys.v32236, maskMove405), (EN.Certificate.SharedKeys.v35040,
      maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), mark85, mark164, template378, [
       (EN.Certificate.SharedKeys.v32249, maskMove405), (EN.Certificate.SharedKeys.v35043,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), mark85, mark165, template378, [
       (EN.Certificate.SharedKeys.v32263, maskMove405), (EN.Certificate.SharedKeys.v35031,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 166), mark85, mark166, template378, [
       (EN.Certificate.SharedKeys.v32219, maskMove405), (EN.Certificate.SharedKeys.v35010,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), mark85, mark167, template378, [
       (EN.Certificate.SharedKeys.v32261, maskMove405), (EN.Certificate.SharedKeys.v35023,
       maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), mark85, mark168, template379, [
       (EN.Certificate.SharedKeys.v20108, maskMove520), (EN.Certificate.SharedKeys.v28448,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 169), mark85, mark169, template379, [
       (EN.Certificate.SharedKeys.v20115, maskMove518), (EN.Certificate.SharedKeys.v28475,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), mark85, mark170, template379, [
       (EN.Certificate.SharedKeys.v20114, maskMove520), (EN.Certificate.SharedKeys.v28455,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 171), mark85, mark171, template379, [
       (EN.Certificate.SharedKeys.v20113, maskMove518), (EN.Certificate.SharedKeys.v28470,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), mark85, mark172, template379, [
       (EN.Certificate.SharedKeys.v20107, maskMove518), (EN.Certificate.SharedKeys.v28461,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), mark85, mark173, template379, [
       (EN.Certificate.SharedKeys.v20116, maskMove520), (EN.Certificate.SharedKeys.v28473,
       maskMove1090)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), mark85, mark174, template380, [
       (EN.Certificate.SharedKeys.v23654, maskMove525), (EN.Certificate.SharedKeys.v32596,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), mark85, mark175, template380, [
       (EN.Certificate.SharedKeys.v23664, maskMove523), (EN.Certificate.SharedKeys.v32641,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), mark85, mark176, template380, [
       (EN.Certificate.SharedKeys.v23663, maskMove523), (EN.Certificate.SharedKeys.v32635,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), mark85, mark177, template380, [
       (EN.Certificate.SharedKeys.v23661, maskMove525), (EN.Certificate.SharedKeys.v32613,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), mark85, mark178, template380, [
       (EN.Certificate.SharedKeys.v23660, maskMove523), (EN.Certificate.SharedKeys.v32631,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), mark85, mark179, template380, [
       (EN.Certificate.SharedKeys.v23653, maskMove523), (EN.Certificate.SharedKeys.v32620,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), mark85, mark180, template380, [
       (EN.Certificate.SharedKeys.v23665, maskMove525), (EN.Certificate.SharedKeys.v32638,
       maskMove1095)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), mark85, mark181, template381, [
       (EN.Certificate.SharedKeys.v28448, maskMove539), (EN.Certificate.SharedKeys.v34951,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), mark85, mark182, template381, [
       (EN.Certificate.SharedKeys.v28475, maskMove539), (EN.Certificate.SharedKeys.v34960,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), mark85, mark183, template381, [
       (EN.Certificate.SharedKeys.v28440, maskMove539), (EN.Certificate.SharedKeys.v34956,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), mark85, mark184, template381, [
       (EN.Certificate.SharedKeys.v28466, maskMove539), (EN.Certificate.SharedKeys.v34959,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), mark85, mark185, template381, [
       (EN.Certificate.SharedKeys.v28476, maskMove539), (EN.Certificate.SharedKeys.v34947,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), mark85, mark186, template381, [
       (EN.Certificate.SharedKeys.v28461, maskMove539), (EN.Certificate.SharedKeys.v34933,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), mark85, mark187, template381, [
       (EN.Certificate.SharedKeys.v28473, maskMove539), (EN.Certificate.SharedKeys.v34939,
       maskMove1105)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), mark85, mark188, template382, [
       (EN.Certificate.SharedKeys.v32596, maskMove544), (EN.Certificate.SharedKeys.v35077,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), mark85, mark189, template382, [
       (EN.Certificate.SharedKeys.v32641, maskMove544), (EN.Certificate.SharedKeys.v35086,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 190), mark85, mark190, template382, [
       (EN.Certificate.SharedKeys.v32635, maskMove544), (EN.Certificate.SharedKeys.v35059,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 191), mark85, mark191, template382, [
       (EN.Certificate.SharedKeys.v32605, maskMove544), (EN.Certificate.SharedKeys.v35082,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 192), mark85, mark192, template382, [
       (EN.Certificate.SharedKeys.v32626, maskMove544), (EN.Certificate.SharedKeys.v35085,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 193), mark85, mark193, template382, [
       (EN.Certificate.SharedKeys.v32640, maskMove544), (EN.Certificate.SharedKeys.v35073,
       maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 194), mark85, mark194, template382, [
       (EN.Certificate.SharedKeys.v32620, maskMove544), (EN.Certificate.SharedKeys.v35052,
       maskMove1108)]⟩] (by checked_rfl)

end Representatives9856

namespace Representatives9888


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 195), mark85, mark195, template382, [
      (EN.Certificate.SharedKeys.v32638, maskMove544), (EN.Certificate.SharedKeys.v35065,
      maskMove1108)]⟩,
     ⟨(blockIndex 85), (blockIndex 196), mark85, mark196, template383, [
       (EN.Certificate.SharedKeys.v20217, maskMove576), (EN.Certificate.SharedKeys.v28679,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 197), mark85, mark197, template383, [
       (EN.Certificate.SharedKeys.v20235, maskMove576), (EN.Certificate.SharedKeys.v28706,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 198), mark85, mark198, template383, [
       (EN.Certificate.SharedKeys.v20224, maskMove576), (EN.Certificate.SharedKeys.v28686,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 199), mark85, mark199, template383, [
       (EN.Certificate.SharedKeys.v20232, maskMove576), (EN.Certificate.SharedKeys.v28701,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 200), mark85, mark200, template383, [
       (EN.Certificate.SharedKeys.v20211, maskMove576), (EN.Certificate.SharedKeys.v28662,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 201), mark85, mark201, template383, [
       (EN.Certificate.SharedKeys.v20228, maskMove576), (EN.Certificate.SharedKeys.v28692,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 202), mark85, mark202, template383, [
       (EN.Certificate.SharedKeys.v20234, maskMove576), (EN.Certificate.SharedKeys.v28704,
       maskMove1140)]⟩,
     ⟨(blockIndex 85), (blockIndex 203), mark85, mark203, template384, [
       (EN.Certificate.SharedKeys.v23703, maskMove579), (EN.Certificate.SharedKeys.v32728,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 204), mark85, mark204, template384, [
       (EN.Certificate.SharedKeys.v23727, maskMove579), (EN.Certificate.SharedKeys.v32773,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 205), mark85, mark205, template384, [
       (EN.Certificate.SharedKeys.v23724, maskMove579), (EN.Certificate.SharedKeys.v32767,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 206), mark85, mark206, template384, [
       (EN.Certificate.SharedKeys.v23711, maskMove579), (EN.Certificate.SharedKeys.v32745,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 207), mark85, mark207, template384, [
       (EN.Certificate.SharedKeys.v23721, maskMove579), (EN.Certificate.SharedKeys.v32763,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 208), mark85, mark208, template384, [
       (EN.Certificate.SharedKeys.v23696, maskMove579), (EN.Certificate.SharedKeys.v32718,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), mark85, mark209, template384, [
       (EN.Certificate.SharedKeys.v23716, maskMove579), (EN.Certificate.SharedKeys.v32752,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), mark85, mark210, template384, [
       (EN.Certificate.SharedKeys.v23726, maskMove579), (EN.Certificate.SharedKeys.v32770,
       maskMove1143)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), mark85, mark211, template385, [
       (EN.Certificate.SharedKeys.v28679, maskMove588), (EN.Certificate.SharedKeys.v34993,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), mark85, mark212, template385, [
       (EN.Certificate.SharedKeys.v28706, maskMove588), (EN.Certificate.SharedKeys.v35002,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 213), mark85, mark213, template385, [
       (EN.Certificate.SharedKeys.v28671, maskMove588), (EN.Certificate.SharedKeys.v34998,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 214), mark85, mark214, template385, [
       (EN.Certificate.SharedKeys.v28697, maskMove588), (EN.Certificate.SharedKeys.v35001,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), mark85, mark215, template385, [
       (EN.Certificate.SharedKeys.v28707, maskMove588), (EN.Certificate.SharedKeys.v34989,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), mark85, mark216, template385, [
       (EN.Certificate.SharedKeys.v28662, maskMove588), (EN.Certificate.SharedKeys.v34968,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 217), mark85, mark217, template385, [
       (EN.Certificate.SharedKeys.v28692, maskMove588), (EN.Certificate.SharedKeys.v34975,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), mark85, mark218, template385, [
       (EN.Certificate.SharedKeys.v28704, maskMove588), (EN.Certificate.SharedKeys.v34981,
       maskMove1150)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), mark85, mark219, template386, [
       (EN.Certificate.SharedKeys.v32728, maskMove590), (EN.Certificate.SharedKeys.v35128,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), mark85, mark220, template386, [
       (EN.Certificate.SharedKeys.v32773, maskMove590), (EN.Certificate.SharedKeys.v35137,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), mark85, mark221, template386, [
       (EN.Certificate.SharedKeys.v32767, maskMove590), (EN.Certificate.SharedKeys.v35110,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), mark85, mark222, template386, [
       (EN.Certificate.SharedKeys.v32737, maskMove590), (EN.Certificate.SharedKeys.v35133,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 223), mark85, mark223, template386, [
       (EN.Certificate.SharedKeys.v32758, maskMove590), (EN.Certificate.SharedKeys.v35136,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 224), mark85, mark224, template386, [
       (EN.Certificate.SharedKeys.v32772, maskMove590), (EN.Certificate.SharedKeys.v35124,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), mark85, mark225, template386, [
       (EN.Certificate.SharedKeys.v32718, maskMove590), (EN.Certificate.SharedKeys.v35095,
       maskMove1154)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), mark85, mark226, template386, [
       (EN.Certificate.SharedKeys.v32752, maskMove590), (EN.Certificate.SharedKeys.v35103,
       maskMove1154)]⟩] (by checked_rfl)

end Representatives9888

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9920


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 227), mark85, mark227, template386, [
      (EN.Certificate.SharedKeys.v32770, maskMove590), (EN.Certificate.SharedKeys.v35116,
      maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), mark86, mark86, template371, [
       (EN.Certificate.SharedKeys.v17456, maskMove243), (EN.Certificate.SharedKeys.v25070,
       maskMove815)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), mark86, mark87, template371, [
       (EN.Certificate.SharedKeys.v17458, maskMove243), (EN.Certificate.SharedKeys.v25072,
       maskMove815)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), mark86, mark88, template371, [
       (EN.Certificate.SharedKeys.v17457, maskMove244), (EN.Certificate.SharedKeys.v25064,
       maskMove816)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), mark86, mark89, template371, [
       (EN.Certificate.SharedKeys.v17459, maskMove244), (EN.Certificate.SharedKeys.v25071,
       maskMove816)]⟩,
     ⟨(blockIndex 86), (blockIndex 90), mark86, mark90, template372, [
       (EN.Certificate.SharedKeys.v20035, maskMove248), (EN.Certificate.SharedKeys.v28138,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 91), mark86, mark91, template372, [
       (EN.Certificate.SharedKeys.v20052, maskMove248), (EN.Certificate.SharedKeys.v28167,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), mark86, mark92, template372, [
       (EN.Certificate.SharedKeys.v20051, maskMove248), (EN.Certificate.SharedKeys.v28166,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), mark86, mark93, template372, [
       (EN.Certificate.SharedKeys.v20046, maskMove248), (EN.Certificate.SharedKeys.v28162,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), mark86, mark94, template372, [
       (EN.Certificate.SharedKeys.v20049, maskMove248), (EN.Certificate.SharedKeys.v28165,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 95), mark86, mark95, template372, [
       (EN.Certificate.SharedKeys.v20041, maskMove248), (EN.Certificate.SharedKeys.v28147,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 96), mark86, mark96, template372, [
       (EN.Certificate.SharedKeys.v20048, maskMove248), (EN.Certificate.SharedKeys.v28163,
       maskMove817)]⟩,
     ⟨(blockIndex 86), (blockIndex 97), mark86, mark97, template373, [
       (EN.Certificate.SharedKeys.v25056, maskMove252), (EN.Certificate.SharedKeys.v34724,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 98), mark86, mark98, template373, [
       (EN.Certificate.SharedKeys.v25068, maskMove252), (EN.Certificate.SharedKeys.v34736,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 99), mark86, mark99, template373, [
       (EN.Certificate.SharedKeys.v25062, maskMove252), (EN.Certificate.SharedKeys.v34729,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 100), mark86, mark100, template373, [
       (EN.Certificate.SharedKeys.v25065, maskMove252), (EN.Certificate.SharedKeys.v34734,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 101), mark86, mark101, template373, [
       (EN.Certificate.SharedKeys.v25069, maskMove252), (EN.Certificate.SharedKeys.v34732,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 102), mark86, mark102, template373, [
       (EN.Certificate.SharedKeys.v25063, maskMove252), (EN.Certificate.SharedKeys.v34718,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 103), mark86, mark103, template373, [
       (EN.Certificate.SharedKeys.v25066, maskMove252), (EN.Certificate.SharedKeys.v34731,
       maskMove820)]⟩,
     ⟨(blockIndex 86), (blockIndex 104), mark86, mark104, template374, [
       (EN.Certificate.SharedKeys.v28137, maskMove256), (EN.Certificate.SharedKeys.v34893,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 105), mark86, mark105, template374, [
       (EN.Certificate.SharedKeys.v28160, maskMove256), (EN.Certificate.SharedKeys.v34900,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 106), mark86, mark106, template374, [
       (EN.Certificate.SharedKeys.v28159, maskMove256), (EN.Certificate.SharedKeys.v34881,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 107), mark86, mark107, template374, [
       (EN.Certificate.SharedKeys.v28154, maskMove256), (EN.Certificate.SharedKeys.v34896,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 108), mark86, mark108, template374, [
       (EN.Certificate.SharedKeys.v28157, maskMove256), (EN.Certificate.SharedKeys.v34898,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 109), mark86, mark109, template374, [
       (EN.Certificate.SharedKeys.v28161, maskMove256), (EN.Certificate.SharedKeys.v34887,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 110), mark86, mark110, template374, [
       (EN.Certificate.SharedKeys.v28146, maskMove256), (EN.Certificate.SharedKeys.v34868,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 111), mark86, mark111, template374, [
       (EN.Certificate.SharedKeys.v28156, maskMove256), (EN.Certificate.SharedKeys.v34875,
       maskMove824)]⟩,
     ⟨(blockIndex 86), (blockIndex 140), mark86, mark140, template375, [
       (EN.Certificate.SharedKeys.v19897, maskMove383), (EN.Certificate.SharedKeys.v27620,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 141), mark86, mark141, template375, [
       (EN.Certificate.SharedKeys.v19898, maskMove386), (EN.Certificate.SharedKeys.v27622,
       maskMove957)]⟩,
     ⟨(blockIndex 86), (blockIndex 144), mark86, mark144, template375, [
       (EN.Certificate.SharedKeys.v19897, maskMove384), (EN.Certificate.SharedKeys.v27613,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 145), mark86, mark145, template375, [
       (EN.Certificate.SharedKeys.v19898, maskMove387), (EN.Certificate.SharedKeys.v27621,
       maskMove957)]⟩,
     ⟨(blockIndex 86), (blockIndex 146), mark86, mark146, template376, [
       (EN.Certificate.SharedKeys.v23528, maskMove389), (EN.Certificate.SharedKeys.v32222,
       maskMove958)]⟩] (by checked_rfl)

end Representatives9920

namespace Representatives9952


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 147), mark86, mark147, template376, [
      (EN.Certificate.SharedKeys.v23538, maskMove389), (EN.Certificate.SharedKeys.v32243,
      maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 148), mark86, mark148, template376, [
       (EN.Certificate.SharedKeys.v23537, maskMove389), (EN.Certificate.SharedKeys.v32240,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 149), mark86, mark149, template376, [
       (EN.Certificate.SharedKeys.v23533, maskMove389), (EN.Certificate.SharedKeys.v32237,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 150), mark86, mark150, template376, [
       (EN.Certificate.SharedKeys.v23535, maskMove389), (EN.Certificate.SharedKeys.v32239,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), mark86, mark151, template376, [
       (EN.Certificate.SharedKeys.v23528, maskMove391), (EN.Certificate.SharedKeys.v32213,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), mark86, mark152, template376, [
       (EN.Certificate.SharedKeys.v23538, maskMove391), (EN.Certificate.SharedKeys.v32241,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 153), mark86, mark153, template377, [
       (EN.Certificate.SharedKeys.v27613, maskMove400), (EN.Certificate.SharedKeys.v34911,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 154), mark86, mark154, template377, [
       (EN.Certificate.SharedKeys.v27615, maskMove400), (EN.Certificate.SharedKeys.v34922,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), mark86, mark155, template377, [
       (EN.Certificate.SharedKeys.v27610, maskMove400), (EN.Certificate.SharedKeys.v34916,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), mark86, mark156, template377, [
       (EN.Certificate.SharedKeys.v27616, maskMove400), (EN.Certificate.SharedKeys.v34920,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), mark86, mark157, template377, [
       (EN.Certificate.SharedKeys.v27618, maskMove400), (EN.Certificate.SharedKeys.v34918,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), mark86, mark158, template377, [
       (EN.Certificate.SharedKeys.v27611, maskMove399), (EN.Certificate.SharedKeys.v34907,
       maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 159), mark86, mark159, template377, [
       (EN.Certificate.SharedKeys.v27614, maskMove400), (EN.Certificate.SharedKeys.v34913,
       maskMove965)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), mark86, mark160, template378, [
       (EN.Certificate.SharedKeys.v32221, maskMove405), (EN.Certificate.SharedKeys.v35033,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), mark86, mark161, template378, [
       (EN.Certificate.SharedKeys.v32236, maskMove405), (EN.Certificate.SharedKeys.v35040,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), mark86, mark162, template378, [
       (EN.Certificate.SharedKeys.v32233, maskMove405), (EN.Certificate.SharedKeys.v35015,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), mark86, mark163, template378, [
       (EN.Certificate.SharedKeys.v32229, maskMove405), (EN.Certificate.SharedKeys.v35036,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), mark86, mark164, template378, [
       (EN.Certificate.SharedKeys.v32231, maskMove405), (EN.Certificate.SharedKeys.v35038,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), mark86, mark165, template378, [
       (EN.Certificate.SharedKeys.v32235, maskMove405), (EN.Certificate.SharedKeys.v35027,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 166), mark86, mark166, template378, [
       (EN.Certificate.SharedKeys.v32212, maskMove405), (EN.Certificate.SharedKeys.v35008,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), mark86, mark167, template378, [
       (EN.Certificate.SharedKeys.v32234, maskMove405), (EN.Certificate.SharedKeys.v35021,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), mark86, mark168, template379, [
       (EN.Certificate.SharedKeys.v20104, maskMove520), (EN.Certificate.SharedKeys.v28443,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 169), mark86, mark169, template379, [
       (EN.Certificate.SharedKeys.v20114, maskMove520), (EN.Certificate.SharedKeys.v28455,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), mark86, mark170, template379, [
       (EN.Certificate.SharedKeys.v20109, maskMove520), (EN.Certificate.SharedKeys.v28450,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), mark86, mark171, template379, [
       (EN.Certificate.SharedKeys.v20111, maskMove520), (EN.Certificate.SharedKeys.v28453,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), mark86, mark172, template379, [
       (EN.Certificate.SharedKeys.v20106, maskMove518), (EN.Certificate.SharedKeys.v28451,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 173), mark86, mark173, template379, [
       (EN.Certificate.SharedKeys.v20113, maskMove520), (EN.Certificate.SharedKeys.v28454,
       maskMove1090)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), mark86, mark174, template380, [
       (EN.Certificate.SharedKeys.v23649, maskMove525), (EN.Certificate.SharedKeys.v32589,
       maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), mark86, mark175, template380, [
       (EN.Certificate.SharedKeys.v23661, maskMove525), (EN.Certificate.SharedKeys.v32613,
       maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), mark86, mark176, template380, [
       (EN.Certificate.SharedKeys.v23659, maskMove525), (EN.Certificate.SharedKeys.v32610,
       maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), mark86, mark177, template380, [
       (EN.Certificate.SharedKeys.v23655, maskMove525), (EN.Certificate.SharedKeys.v32606,
       maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), mark86, mark178, template380, [
       (EN.Certificate.SharedKeys.v23657, maskMove525), (EN.Certificate.SharedKeys.v32609,
       maskMove1095)]⟩] (by checked_rfl)

end Representatives9952

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9984


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 179), mark86, mark179, template380, [
      (EN.Certificate.SharedKeys.v23651, maskMove523), (EN.Certificate.SharedKeys.v32607,
      maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), mark86, mark180, template380, [
       (EN.Certificate.SharedKeys.v23660, maskMove525), (EN.Certificate.SharedKeys.v32611,
       maskMove1095)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), mark86, mark181, template381, [
       (EN.Certificate.SharedKeys.v28434, maskMove539), (EN.Certificate.SharedKeys.v34949,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), mark86, mark182, template381, [
       (EN.Certificate.SharedKeys.v28440, maskMove539), (EN.Certificate.SharedKeys.v34956,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), mark86, mark183, template381, [
       (EN.Certificate.SharedKeys.v28433, maskMove539), (EN.Certificate.SharedKeys.v34952,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), mark86, mark184, template381, [
       (EN.Certificate.SharedKeys.v28437, maskMove539), (EN.Certificate.SharedKeys.v34954,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 185), mark86, mark185, template381, [
       (EN.Certificate.SharedKeys.v28441, maskMove539), (EN.Certificate.SharedKeys.v34943,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 186), mark86, mark186, template381, [
       (EN.Certificate.SharedKeys.v28436, maskMove539), (EN.Certificate.SharedKeys.v34931,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), mark86, mark187, template381, [
       (EN.Certificate.SharedKeys.v28439, maskMove539), (EN.Certificate.SharedKeys.v34937,
       maskMove1105)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), mark86, mark188, template382, [
       (EN.Certificate.SharedKeys.v32588, maskMove544), (EN.Certificate.SharedKeys.v35075,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), mark86, mark189, template382, [
       (EN.Certificate.SharedKeys.v32605, maskMove544), (EN.Certificate.SharedKeys.v35082,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), mark86, mark190, template382, [
       (EN.Certificate.SharedKeys.v32602, maskMove544), (EN.Certificate.SharedKeys.v35057,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 191), mark86, mark191, template382, [
       (EN.Certificate.SharedKeys.v32597, maskMove544), (EN.Certificate.SharedKeys.v35078,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), mark86, mark192, template382, [
       (EN.Certificate.SharedKeys.v32600, maskMove544), (EN.Certificate.SharedKeys.v35080,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), mark86, mark193, template382, [
       (EN.Certificate.SharedKeys.v32604, maskMove544), (EN.Certificate.SharedKeys.v35069,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), mark86, mark194, template382, [
       (EN.Certificate.SharedKeys.v32599, maskMove544), (EN.Certificate.SharedKeys.v35050,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), mark86, mark195, template382, [
       (EN.Certificate.SharedKeys.v32603, maskMove544), (EN.Certificate.SharedKeys.v35063,
       maskMove1108)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), mark86, mark196, template383, [
       (EN.Certificate.SharedKeys.v20213, maskMove576), (EN.Certificate.SharedKeys.v28674,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), mark86, mark197, template383, [
       (EN.Certificate.SharedKeys.v20224, maskMove576), (EN.Certificate.SharedKeys.v28686,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), mark86, mark198, template383, [
       (EN.Certificate.SharedKeys.v20218, maskMove576), (EN.Certificate.SharedKeys.v28681,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), mark86, mark199, template383, [
       (EN.Certificate.SharedKeys.v20221, maskMove576), (EN.Certificate.SharedKeys.v28684,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), mark86, mark200, template383, [
       (EN.Certificate.SharedKeys.v20207, maskMove576), (EN.Certificate.SharedKeys.v28657,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 201), mark86, mark201, template383, [
       (EN.Certificate.SharedKeys.v20220, maskMove576), (EN.Certificate.SharedKeys.v28682,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), mark86, mark202, template383, [
       (EN.Certificate.SharedKeys.v20223, maskMove576), (EN.Certificate.SharedKeys.v28685,
       maskMove1140)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), mark86, mark203, template384, [
       (EN.Certificate.SharedKeys.v23698, maskMove579), (EN.Certificate.SharedKeys.v32721,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), mark86, mark204, template384, [
       (EN.Certificate.SharedKeys.v23711, maskMove579), (EN.Certificate.SharedKeys.v32745,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 205), mark86, mark205, template384, [
       (EN.Certificate.SharedKeys.v23709, maskMove579), (EN.Certificate.SharedKeys.v32742,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), mark86, mark206, template384, [
       (EN.Certificate.SharedKeys.v23704, maskMove579), (EN.Certificate.SharedKeys.v32738,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), mark86, mark207, template384, [
       (EN.Certificate.SharedKeys.v23707, maskMove579), (EN.Certificate.SharedKeys.v32741,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), mark86, mark208, template384, [
       (EN.Certificate.SharedKeys.v23691, maskMove579), (EN.Certificate.SharedKeys.v32711,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), mark86, mark209, template384, [
       (EN.Certificate.SharedKeys.v23706, maskMove579), (EN.Certificate.SharedKeys.v32739,
       maskMove1143)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), mark86, mark210, template384, [
       (EN.Certificate.SharedKeys.v23710, maskMove579), (EN.Certificate.SharedKeys.v32743,
       maskMove1143)]⟩] (by checked_rfl)

end Representatives9984

namespace Representatives10016


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 211), mark86, mark211, template385, [
      (EN.Certificate.SharedKeys.v28665, maskMove588), (EN.Certificate.SharedKeys.v34991,
      maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), mark86, mark212, template385, [
       (EN.Certificate.SharedKeys.v28671, maskMove588), (EN.Certificate.SharedKeys.v34998,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), mark86, mark213, template385, [
       (EN.Certificate.SharedKeys.v28664, maskMove588), (EN.Certificate.SharedKeys.v34994,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), mark86, mark214, template385, [
       (EN.Certificate.SharedKeys.v28668, maskMove588), (EN.Certificate.SharedKeys.v34996,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), mark86, mark215, template385, [
       (EN.Certificate.SharedKeys.v28672, maskMove588), (EN.Certificate.SharedKeys.v34985,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), mark86, mark216, template385, [
       (EN.Certificate.SharedKeys.v28655, maskMove588), (EN.Certificate.SharedKeys.v34966,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 217), mark86, mark217, template385, [
       (EN.Certificate.SharedKeys.v28667, maskMove588), (EN.Certificate.SharedKeys.v34973,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 218), mark86, mark218, template385, [
       (EN.Certificate.SharedKeys.v28670, maskMove588), (EN.Certificate.SharedKeys.v34979,
       maskMove1150)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), mark86, mark219, template386, [
       (EN.Certificate.SharedKeys.v32720, maskMove590), (EN.Certificate.SharedKeys.v35126,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), mark86, mark220, template386, [
       (EN.Certificate.SharedKeys.v32737, maskMove590), (EN.Certificate.SharedKeys.v35133,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), mark86, mark221, template386, [
       (EN.Certificate.SharedKeys.v32734, maskMove590), (EN.Certificate.SharedKeys.v35108,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), mark86, mark222, template386, [
       (EN.Certificate.SharedKeys.v32729, maskMove590), (EN.Certificate.SharedKeys.v35129,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 223), mark86, mark223, template386, [
       (EN.Certificate.SharedKeys.v32732, maskMove590), (EN.Certificate.SharedKeys.v35131,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), mark86, mark224, template386, [
       (EN.Certificate.SharedKeys.v32736, maskMove590), (EN.Certificate.SharedKeys.v35120,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), mark86, mark225, template386, [
       (EN.Certificate.SharedKeys.v32710, maskMove590), (EN.Certificate.SharedKeys.v35093,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), mark86, mark226, template386, [
       (EN.Certificate.SharedKeys.v32731, maskMove590), (EN.Certificate.SharedKeys.v35101,
       maskMove1154)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), mark86, mark227, template386, [
       (EN.Certificate.SharedKeys.v32735, maskMove590), (EN.Certificate.SharedKeys.v35114,
       maskMove1154)]⟩,
     ⟨(blockIndex 87), (blockIndex 87), mark87, mark87, template371, [
       (EN.Certificate.SharedKeys.v17461, maskMove243), (EN.Certificate.SharedKeys.v25080,
       maskMove815)]⟩,
     ⟨(blockIndex 87), (blockIndex 88), mark87, mark88, template371, [
       (EN.Certificate.SharedKeys.v17459, maskMove245), (EN.Certificate.SharedKeys.v25067,
       maskMove816)]⟩,
     ⟨(blockIndex 87), (blockIndex 89), mark87, mark89, template371, [
       (EN.Certificate.SharedKeys.v17462, maskMove244), (EN.Certificate.SharedKeys.v25077,
       maskMove816)]⟩,
     ⟨(blockIndex 87), (blockIndex 90), mark87, mark90, template372, [
       (EN.Certificate.SharedKeys.v20037, maskMove248), (EN.Certificate.SharedKeys.v28141,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 91), mark87, mark91, template372, [
       (EN.Certificate.SharedKeys.v20060, maskMove248), (EN.Certificate.SharedKeys.v28182,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 92), mark87, mark92, template372, [
       (EN.Certificate.SharedKeys.v20059, maskMove248), (EN.Certificate.SharedKeys.v28181,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 93), mark87, mark93, template372, [
       (EN.Certificate.SharedKeys.v20049, maskMove248), (EN.Certificate.SharedKeys.v28165,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 94), mark87, mark94, template372, [
       (EN.Certificate.SharedKeys.v20057, maskMove248), (EN.Certificate.SharedKeys.v28180,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 95), mark87, mark95, template372, [
       (EN.Certificate.SharedKeys.v20043, maskMove248), (EN.Certificate.SharedKeys.v28150,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 96), mark87, mark96, template372, [
       (EN.Certificate.SharedKeys.v20054, maskMove248), (EN.Certificate.SharedKeys.v28171,
       maskMove817)]⟩,
     ⟨(blockIndex 87), (blockIndex 97), mark87, mark97, template373, [
       (EN.Certificate.SharedKeys.v25058, maskMove252), (EN.Certificate.SharedKeys.v34727,
       maskMove820)]⟩,
     ⟨(blockIndex 87), (blockIndex 98), mark87, mark98, template373, [
       (EN.Certificate.SharedKeys.v25078, maskMove252), (EN.Certificate.SharedKeys.v34748,
       maskMove820)]⟩,
     ⟨(blockIndex 87), (blockIndex 99), mark87, mark99, template373, [
       (EN.Certificate.SharedKeys.v25065, maskMove252), (EN.Certificate.SharedKeys.v34734,
       maskMove820)]⟩,
     ⟨(blockIndex 87), (blockIndex 100), mark87, mark100, template373, [
       (EN.Certificate.SharedKeys.v25075, maskMove252), (EN.Certificate.SharedKeys.v34746,
       maskMove820)]⟩,
     ⟨(blockIndex 87), (blockIndex 101), mark87, mark101, template373, [
       (EN.Certificate.SharedKeys.v25079, maskMove252), (EN.Certificate.SharedKeys.v34743,
       maskMove820)]⟩] (by checked_rfl)

end Representatives10016

end EN.Certificate.ReplayFlagActions.Block325
end
end
end
