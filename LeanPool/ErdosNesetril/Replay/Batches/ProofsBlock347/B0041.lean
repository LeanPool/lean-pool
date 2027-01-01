/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.WitnessPack346350
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block347.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0452606
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock347FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock347MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock347MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block347.Routes000
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Gluing
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock347TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P056

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock347.B0041 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18624


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46836,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42764,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46847,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42751,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46833,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42768,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46849,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 302)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark302
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove687),
      (EN.Certificate.SharedKeys.v47346,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1393)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 303)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark303
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42327,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove688),
      (EN.Certificate.SharedKeys.v47348,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1393)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 304)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark304
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42320,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove687),
      (EN.Certificate.SharedKeys.v47349,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1394)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 313)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark313
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46252,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove690),
      (EN.Certificate.SharedKeys.v47431,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1398)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 314)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark314
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46253,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove691),
      (EN.Certificate.SharedKeys.v47427,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1398)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 315)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark315
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46220,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove690),
      (EN.Certificate.SharedKeys.v47430,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1398)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 316)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark316
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46527,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47447,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46515,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47460,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 318)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark318
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46538,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47473,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46518,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47472,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46535,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 321)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark321
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46550,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47488,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 322)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark322
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46563,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47495,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46553,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46562,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47479,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47503,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47499,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46560,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47393,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42561,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47368,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42582,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47392,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47381,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47390,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42585,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47400,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42579,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47396,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42576,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47376,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47398,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18624
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18656


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47395,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43226,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47458,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43198,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47440,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43217,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47466,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43208,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47454,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43226,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47444,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43243,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47481,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43247,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47495,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43245,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43242,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47489,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43243,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47476,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43247,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47491,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43245,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47485,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46705,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47519,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47517,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46706,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47537,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46704,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47529,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46677,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47541,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47549,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46708,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47546,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47519,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1478)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47548,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46690,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47517,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46713,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47537,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46709,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47529,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46989,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46966,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47572,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47000,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46977,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46989,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47016,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47596,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47029,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47604,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18656
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18688


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47026,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47028,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1484)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47024,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47603,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47016,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47572,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47029,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 258) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47026,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 259)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template386 [
      (EN.Certificate.SharedKeys.v36575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove648),
      (EN.Certificate.SharedKeys.v46017,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1342)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 260)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template386 [
      (EN.Certificate.SharedKeys.v36578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove648),
      (EN.Certificate.SharedKeys.v46022,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1342)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 270)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark270
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template387 [
      (EN.Certificate.SharedKeys.v41990,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove651),
      (EN.Certificate.SharedKeys.v46584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1348)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 271)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark271
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template387 [
      (EN.Certificate.SharedKeys.v42000,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove652),
      (EN.Certificate.SharedKeys.v46592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1350)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 272)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42687,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46791,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 273)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46788,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46821,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42700,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46810,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46801,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 277)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark277
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46827,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 278)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark278
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46843,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42759,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46842,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46835,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42758,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46841,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46832,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42762,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46844,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 303)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark303
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42333,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove687),
      (EN.Certificate.SharedKeys.v47353,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1391)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 304)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark304
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove687),
      (EN.Certificate.SharedKeys.v47350,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1394)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 314)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark314
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46255,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove690),
      (EN.Certificate.SharedKeys.v47425,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1398)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 315)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark315
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46221,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove690),
      (EN.Certificate.SharedKeys.v47426,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1399)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 316)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark316
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46528,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47445,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46516,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47459,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 318)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark318
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46539,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47471,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46519,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47471,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46536,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47445,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 321)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark321
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46551,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47486,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18688
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18720


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 322)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark322
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47498,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47478,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46559,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47502,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47498,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46561,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47394,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47370,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42615,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47404,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47382,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42589,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47402,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42618,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47418,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42612,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47414,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47391,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42600,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47378,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42619,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47416,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47413,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43229,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47457,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43200,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43219,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47467,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43210,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47455,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43229,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47443,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43250,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47482,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43259,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43257,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47498,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43244,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47490,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43250,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47477,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43259,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47497,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43257,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47484,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46716,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47518,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46664,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47516,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46717,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47536,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18720
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18752


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47528,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46678,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47540,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47546,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46719,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47545,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47518,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1478)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47544,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46691,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47516,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46724,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47536,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46720,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47528,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46990,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46967,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47571,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47001,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47591,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46978,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46990,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47557,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47017,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47595,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47034,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47031,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47600,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47033,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1484)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47025,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47599,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47017,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47571,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47034,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47591,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 259) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47031,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 260)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template386 [
      (EN.Certificate.SharedKeys.v36584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove648),
      (EN.Certificate.SharedKeys.v46037,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1342)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 271)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark271
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template387 [
      (EN.Certificate.SharedKeys.v42031,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove651),
      (EN.Certificate.SharedKeys.v46599,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1348)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 272)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42693,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46795,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 273)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46795,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42739,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46824,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42706,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46817,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42718,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46804,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 277)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark277
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46830,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 278)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark278
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42781,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46851,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42774,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46846,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18752
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18784


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42778,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46839,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1353)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46851,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46839,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template388 [
      (EN.Certificate.SharedKeys.v42783,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove655),
      (EN.Certificate.SharedKeys.v46854,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1354)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 304)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part012.mark304
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template389 [
      (EN.Certificate.SharedKeys.v42319,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove687),
      (EN.Certificate.SharedKeys.v47347,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1395)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 315)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark315
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template390 [
      (EN.Certificate.SharedKeys.v46214,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove690),
      (EN.Certificate.SharedKeys.v47429,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1398)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 316)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark316
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46528,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46519,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47461,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 318)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark318
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46536,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47472,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46516,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47473,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46539,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47447,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 321)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark321
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47487,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 322)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark322
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46551,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47499,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47479,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46561,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove696),
      (EN.Certificate.SharedKeys.v47504,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1402)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template391 [
      (EN.Certificate.SharedKeys.v46559,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove697),
      (EN.Certificate.SharedKeys.v47495,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1403)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42646,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47399,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47373,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42645,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47409,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47387,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47407,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42648,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47430,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42631,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47424,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47397,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42604,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47385,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47426,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1463)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template392 [
      (EN.Certificate.SharedKeys.v42638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove738),
      (EN.Certificate.SharedKeys.v47421,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1464)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43232,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47461,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43202,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43221,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47472,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18784
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18816


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43212,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47460,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43232,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47447,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43253,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47487,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43266,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47504,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43262,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47502,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43246,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove741),
      (EN.Certificate.SharedKeys.v47494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43253,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47479,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1467)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43266,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template393 [
      (EN.Certificate.SharedKeys.v43262,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove742),
      (EN.Certificate.SharedKeys.v47488,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1466)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47520,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46671,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47520,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47538,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46731,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47532,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46685,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47542,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46772,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47550,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47547,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1476)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46771,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47520,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1478)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47550,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1477)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46698,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47520,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46773,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47538,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1478)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template394 [
      (EN.Certificate.SharedKeys.v46766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove749),
      (EN.Certificate.SharedKeys.v47532,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1479)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46993,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46969,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47003,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46980,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v46993,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47559,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47020,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47597,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47043,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47605,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47037,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47602,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1482)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47042,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1484)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47027,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove755),
      (EN.Certificate.SharedKeys.v47605,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1483)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47020,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18816
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18848


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47043,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1484)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 260) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template395 [
      (EN.Certificate.SharedKeys.v47037,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove756),
      (EN.Certificate.SharedKeys.v47587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1485)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 272)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43314,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47101,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 273)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43315,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47102,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43318,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47105,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43316,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47104,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43317,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47103,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43320,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47107,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43319,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47106,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43321,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47109,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 316)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark316
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47321,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47552,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 318)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark318
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47555,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove701),
      (EN.Certificate.SharedKeys.v47553,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47323,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47559,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47323,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove705),
      (EN.Certificate.SharedKeys.v47557,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47323,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46956,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47607,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46906,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46950,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46933,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46893,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46924,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47610,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46954,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46945,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47432,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47656,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47433,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47658,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47435,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47434,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47657,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47438,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47660,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18848
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives1888


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 191)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part007.mark191
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template77 [
      (EN.Certificate.SharedKeys.v23463,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0001.maskMove236),
      (EN.Certificate.SharedKeys.v32006,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove878)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 192)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark192
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06819,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 193)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark193
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v21998,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32419,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 194)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark194
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06857,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 195)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark195
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22004,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32427,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 196)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark196
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06864,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 197)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark197
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22005,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32428,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 198)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark198
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06870,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 199)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark199
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v21991,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32429,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 200)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark200
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06884,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 201)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark201
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22009,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32433,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 202)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark202
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06891,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 203)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark203
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22010,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32434,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 204)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark204
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06898,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 205)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark205
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22007,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32435,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 206)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark206
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template78 [
      (EN.Certificate.SharedKeys.v06905,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0000.maskMove4)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 207)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark207
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22011,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32436,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 208)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark208
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template79 [
      (EN.Certificate.SharedKeys.v22008,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v32431,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove949)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 209)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark209
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22445,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32477,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 210)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark210
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22452,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32485,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 211)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark211
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22453,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32486,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 212)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark212
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32487,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 213)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark213
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22454,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32468,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 214)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark214
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22458,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32491,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 215)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part008.mark215
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22459,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32492,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 216)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark216
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22456,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 217)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark217
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22460,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 218)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark218
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template80 [
      (EN.Certificate.SharedKeys.v22457,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v32489,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove951)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 219)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark219
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24366,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32959,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 220)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark220
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24381,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32968,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 221)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark221
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24382,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32969,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 222)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark222
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24374,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32970,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives1888
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18880


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47661,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47439,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47661,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47444,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47665,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47442,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47662,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47445,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47552,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47708,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47553,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47555,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47553,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47709,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47556,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47713,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 272) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47557,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47713,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 273)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47110,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47113,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43323,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47112,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43324,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47111,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 277)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark277
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43326,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47114,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 278)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark278
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43329,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47117,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43327,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47116,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43328,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47115,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43331,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47119,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43330,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47118,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47121,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47324,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47576,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 318)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark318
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47326,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove699),
      (EN.Certificate.SharedKeys.v47562,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 321)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark321
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47327,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47579,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 322)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark322
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47329,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18880
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18912


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47328,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47328,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove699),
      (EN.Certificate.SharedKeys.v47567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1406)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47330,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove699),
      (EN.Certificate.SharedKeys.v47583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47331,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove698),
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46906,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46895,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47614,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46903,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46899,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46896,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47618,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46904,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46900,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46885,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47627,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46898,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47622,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46905,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46902,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47624,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47433,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47658,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47432,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47666,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47436,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47669,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47434,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47668,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47435,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47658,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47438,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47670,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47443,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47442,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47672,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47440,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47675,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47439,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47670,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47447,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47445,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47672,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47438,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47660,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47474,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47686,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47477,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47689,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47475,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47688,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18912
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18944


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47438,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47670,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47464,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47680,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47452,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47452,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47662,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1488)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47476,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47695,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47475,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47690,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47479,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47693,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47478,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47692,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47553,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47560,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47716,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47719,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47562,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47718,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47561,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47565,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47720,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47566,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1497)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47572,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47725,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47570,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47720,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 273) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43353,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47144,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43335,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47137,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43344,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47125,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 278)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark278
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43354,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47145,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43338,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove658),
      (EN.Certificate.SharedKeys.v47139,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1357)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43347,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove659),
      (EN.Certificate.SharedKeys.v47129,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1358)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43356,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47147,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43355,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47146,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43357,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47149,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 317)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark317
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47326,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18944
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives18976


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47326,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove705),
      (EN.Certificate.SharedKeys.v47563,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 321)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark321
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47329,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47328,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47329,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove705),
      (EN.Certificate.SharedKeys.v47568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1406)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47330,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47330,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove705),
      (EN.Certificate.SharedKeys.v47585,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46950,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46903,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46947,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47629,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46930,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47630,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46904,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1470)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46948,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47631,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46931,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47632,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46891,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47639,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46922,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47634,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46949,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46943,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47636,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47436,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47669,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47462,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47677,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47450,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47678,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47451,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47464,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47680,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47469,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47468,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47466,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47685,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47465,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47680,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47473,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47471,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47661,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47477,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47689,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives18976
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19008


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47496,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47697,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47482,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47698,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47443,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47469,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47457,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47455,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1489)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47491,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47484,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47693,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1488)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47499,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47699,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47498,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47700,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47555,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47719,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47588,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47727,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47728,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove761),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1494)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47589,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47729,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove761),
      (EN.Certificate.SharedKeys.v47730,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove762),
      (EN.Certificate.SharedKeys.v47713,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1498)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47590,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47729,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 274) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47591,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47730,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43333,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47136,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43334,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47124,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43336,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47138,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43337,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47128,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1358)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43340,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47141,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43339,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47140,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43341,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47143,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 319)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark319
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47324,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47588,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47326,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47564,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19008
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19040


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 323)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark323
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47327,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47589,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47329,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47569,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1406)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47331,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47591,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47330,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46933,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46899,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46930,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47630,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46926,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47629,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46900,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1470)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46931,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47632,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46927,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47631,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46888,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46919,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47633,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46932,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47636,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46929,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47435,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47434,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47668,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47450,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47678,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47448,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47677,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47449,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47659,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47452,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47457,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47456,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47454,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47684,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47453,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47461,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47459,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47439,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47661,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47475,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47688,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47482,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47698,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47480,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47697,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19040
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19072


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47442,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47672,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47468,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47456,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47453,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1488)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47485,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47483,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47692,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1488)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47487,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47700,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47486,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47699,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47562,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47718,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47728,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47576,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47727,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47563,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove761),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1494)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47730,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47579,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47729,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove762),
      (EN.Certificate.SharedKeys.v47713,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1497)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47732,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47582,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47730,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 275) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47585,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47729,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43343,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47123,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43346,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47127,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43350,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47132,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43349,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47131,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43352,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47135,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 320)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark320
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47325,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove704),
      (EN.Certificate.SharedKeys.v47561,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 324)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark324
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47328,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove704),
      (EN.Certificate.SharedKeys.v47566,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove706),
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47331,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove706),
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47332,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove704),
      (EN.Certificate.SharedKeys.v47574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46957,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19072
end
end
end

/- ENReplay.Batches.ProofsBlock347.B0043 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19104


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46907,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47615,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46951,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46934,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46908,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47619,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46952,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46935,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove744),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46894,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47628,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46925,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46955,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47624,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46946,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47436,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47658,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47667,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47463,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47668,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47451,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47669,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47450,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47658,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47464,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47671,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47467,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47672,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47465,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47470,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47676,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47468,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47671,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47472,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47672,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47471,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47673,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47440,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47660,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47476,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47687,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47490,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47688,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47481,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47689,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47444,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47671,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47470,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47458,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47680,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1486)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47454,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47662,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1489)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47492,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47696,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47485,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove758),
      (EN.Certificate.SharedKeys.v47691,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19104
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19136


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47692,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template401 [
      (EN.Certificate.SharedKeys.v47493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove757),
      (EN.Certificate.SharedKeys.v47693,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1487)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47554,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47563,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47717,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47718,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47719,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47562,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47710,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47568,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove761),
      (EN.Certificate.SharedKeys.v47721,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47567,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove762),
      (EN.Certificate.SharedKeys.v47712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1498)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47726,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47582,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47721,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 276) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43363,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47156,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43360,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47152,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43364,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove657),
      (EN.Certificate.SharedKeys.v47158,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1356)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 325)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark325
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47333,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47606,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47334,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove703),
      (EN.Certificate.SharedKeys.v47602,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47335,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove700),
      (EN.Certificate.SharedKeys.v47605,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1404)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46893,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46885,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47627,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46891,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47639,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46888,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46884,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47654,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46887,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47645,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46892,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47651,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46890,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47650,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47444,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47665,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47440,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47675,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47466,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47685,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19136
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19168


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47454,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47684,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47458,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47665,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47476,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47695,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47491,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47485,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47489,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47706,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47481,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47695,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47495,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47493,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47558,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47572,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47725,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47732,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47603,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47736,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47596,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47725,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47604,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1496)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 281) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47732,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43359,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47151,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43362,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47155,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 326)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark326
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47335,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove704),
      (EN.Certificate.SharedKeys.v47600,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47335,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove699),
      (EN.Certificate.SharedKeys.v47601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46916,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47612,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46897,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47626,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46914,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47637,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46911,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47637,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46886,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47653,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46910,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47644,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46915,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46913,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47443,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47664,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47674,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19168
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives1920


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 223)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark223
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24385,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32975,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 224)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark224
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24386,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32976,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 225)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark225
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24384,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32977,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 226)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark226
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24387,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32972,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 227)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark227
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32978,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 228)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark228
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template81 [
      (EN.Certificate.SharedKeys.v24388,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v32973,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove959)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 229)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark229
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24432,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33028,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 230)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark230
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24436,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33037,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 231)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark231
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24438,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33038,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 232)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark232
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v33039,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 233)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark233
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24437,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove308),
      (EN.Certificate.SharedKeys.v33018,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 234)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark234
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24440,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33044,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 235)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark235
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24442,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33045,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 236)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark236
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33046,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 237)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark237
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24441,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove308),
      (EN.Certificate.SharedKeys.v33041,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 238)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark238
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24443,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33047,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 239)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part009.mark239
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template82 [
      (EN.Certificate.SharedKeys.v24444,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33042,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove961)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 240)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark240
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26217,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33663,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 241)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark241
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26216,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33674,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 242)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark242
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26219,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33675,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 243)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark243
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26218,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33676,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 244)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark244
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26221,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33681,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 245)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark245
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26225,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33682,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 246)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark246
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26224,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33683,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 247)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark247
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26223,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33684,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 248)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark248
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26222,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33678,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 249)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark249
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template83 [
      (EN.Certificate.SharedKeys.v26226,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v33679,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove993)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 250)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark250
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26383,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove351),
      (EN.Certificate.SharedKeys.v33754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 251)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark251
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26382,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33765,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 252)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark252
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26386,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 253)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark253
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26384,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 254)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark254
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26385,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives1920
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19200


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47467,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47683,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47455,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47683,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47457,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47664,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47477,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47694,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47497,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47701,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47484,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47701,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47490,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47705,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47482,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47694,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47701,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47498,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47701,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47557,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47714,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47571,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47724,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47591,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47731,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47731,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47714,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1492)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47599,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47735,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47595,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47724,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47731,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1496)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 282) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47600,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47731,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template396 [
      (EN.Certificate.SharedKeys.v43366,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove656),
      (EN.Certificate.SharedKeys.v47162,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1355)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 327)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark327
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template397 [
      (EN.Certificate.SharedKeys.v47334,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove702),
      (EN.Certificate.SharedKeys.v47604,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010.maskMove1405)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46940,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46901,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47628,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46938,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46928,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47639,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46889,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47655,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46920,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47646,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46939,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47650,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1469)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template398 [
      (EN.Certificate.SharedKeys.v46937,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove743),
      (EN.Certificate.SharedKeys.v47651,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1468)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47447,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47665,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47676,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47472,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47684,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19200
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19232


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47460,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47685,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47461,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47665,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47479,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47696,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47500,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1472)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47488,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47494,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47707,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1471)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47487,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47696,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47504,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove745),
      (EN.Certificate.SharedKeys.v47702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1474)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template399 [
      (EN.Certificate.SharedKeys.v47502,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove746),
      (EN.Certificate.SharedKeys.v47703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1473)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47559,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47726,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47732,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1491)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1493)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47605,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47737,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1490)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47597,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove759),
      (EN.Certificate.SharedKeys.v47726,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47605,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47732,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1496)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 283) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template400 [
      (EN.Certificate.SharedKeys.v47602,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove760),
      (EN.Certificate.SharedKeys.v47733,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1495)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 328)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36723,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47268,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36707,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47261,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36719,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47266,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36697,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47251,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36715,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47262,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1502)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36722,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47267,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1502)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43434,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47654,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43404,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47627,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43426,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47645,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43435,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47653,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43415,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47639,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43430,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47651,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43394,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43416,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47628,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19232
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19264


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43431,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47646,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47192,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47759,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47178,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47188,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47193,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47743,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47168,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47764,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47179,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 328) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark328
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47189,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47758,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 329)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36698,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47252,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 330)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark330
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36701,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47255,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36704,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47258,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 332)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark332
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36699,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47254,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 333)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark333
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36702,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47257,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36705,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47260,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36693,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47249,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36700,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47253,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1500)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36703,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47256,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1500)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36706,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47259,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1500)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43404,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47627,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43395,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47614,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43398,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47618,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43401,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47622,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43404,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47626,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43396,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43399,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43402,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43388,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43396,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47615,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43399,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47619,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43402,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43415,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47639,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43405,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47629,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19264
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19296


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43408,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47631,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43412,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43396,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1514)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43399,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove776),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1515)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43411,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47634,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43416,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47637,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43406,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43409,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1513)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43413,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47633,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47178,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47169,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47765,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47172,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47175,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47178,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47170,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47173,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47768,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47176,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47179,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1525)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47164,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47170,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47173,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1527)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 329) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark329
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47176,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 331)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36716,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47263,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 334)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark334
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36717,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47265,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36695,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47250,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1499)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36712,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47259,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1502)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36718,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47264,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1500)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43426,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47645,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43401,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47622,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43423,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47640,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43426,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47644,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19296
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19328


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43411,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47634,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43424,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47643,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43391,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47610,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43411,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43424,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47641,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43430,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47651,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43412,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43427,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47647,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43402,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1514)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43424,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47643,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1514)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43431,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43392,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43413,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove777),
      (EN.Certificate.SharedKeys.v47624,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template405 [
      (EN.Certificate.SharedKeys.v43428,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove775),
      (EN.Certificate.SharedKeys.v47642,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1512)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47188,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47175,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47185,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47771,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47188,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47745,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47176,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove783),
      (EN.Certificate.SharedKeys.v47769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1525)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47186,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47772,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47189,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47747,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1525)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47166,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47762,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47176,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 331) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark331
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47186,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 335)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36692,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47248,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1501)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36694,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47249,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1502)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36696,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove764),
      (EN.Certificate.SharedKeys.v47250,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1502)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43394,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43388,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43391,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47610,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43394,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47612,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19328
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19360


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43392,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43387,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47607,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43392,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47610,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47168,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47764,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47164,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47166,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47762,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47168,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47163,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47759,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47164,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47743,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 335) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part013.mark335
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47166,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47753,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 336)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36709,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47254,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1501)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 337)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark337
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36711,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47257,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1501)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36714,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47260,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1501)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43422,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43397,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43400,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove766),
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1504)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43419,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47633,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43422,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47637,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43407,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47630,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43410,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove766),
      (EN.Certificate.SharedKeys.v47632,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43420,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47636,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43390,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47609,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43407,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43410,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove768),
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1506)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43420,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47634,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47184,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47762,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47171,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47174,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove781),
      (EN.Certificate.SharedKeys.v47769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1527)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47182,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47773,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47184,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47165,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19360
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19392


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47171,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47745,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47174,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove785),
      (EN.Certificate.SharedKeys.v47747,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1527)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 336) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark336
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47182,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47755,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 338)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template402 [
      (EN.Certificate.SharedKeys.v36721,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove763),
      (EN.Certificate.SharedKeys.v47265,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1501)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43433,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47650,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43403,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47624,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43425,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47642,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43433,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43414,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47636,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43429,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47648,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43393,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove765),
      (EN.Certificate.SharedKeys.v47611,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1503)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43414,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template403 [
      (EN.Certificate.SharedKeys.v43429,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0005.maskMove767),
      (EN.Certificate.SharedKeys.v47643,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1505)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47191,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47763,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47177,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47770,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47187,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47774,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47191,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove782),
      (EN.Certificate.SharedKeys.v47749,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1524)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47167,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove780),
      (EN.Certificate.SharedKeys.v47763,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47177,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47749,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 338) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark338
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template404 [
      (EN.Certificate.SharedKeys.v47187,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove784),
      (EN.Certificate.SharedKeys.v47757,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1526)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 339)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43584,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47751,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47752,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43585,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1508)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43587,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43589,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47757,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47758,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43588,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1508)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43590,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47755,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1508)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 351)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark351
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47652,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47776,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47626,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47778,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47644,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47779,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19392
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19424


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47626,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47778,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47644,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47779,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47653,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47777,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47612,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47783,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47637,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47781,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47649,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47782,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47738,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47806,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47741,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47808,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47809,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47739,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47800,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47814,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47745,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47815,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47743,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47810,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47818,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47812,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 339) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark339
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47747,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47813,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 340)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43571,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47738,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 341)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark341
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43572,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47739,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43573,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43574,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47741,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43576,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47745,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47747,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47749,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43575,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47743,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43576,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43577,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43578,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47614,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47784,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47618,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47785,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47622,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47786,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 355)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark355
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47615,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47790,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 356)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark356
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47619,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47791,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1520)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19424
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19456


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47792,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47628,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47781,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1518)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47793,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47616,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47787,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47620,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47788,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47624,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47789,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47741,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47808,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47738,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47819,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47739,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47820,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47821,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47741,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47801,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47825,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47826,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47827,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47812,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47743,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47828,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47822,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47823,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 340) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark340
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47824,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 342)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43579,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47751,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43580,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1508)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43582,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47755,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47757,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43581,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47753,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43582,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43583,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47622,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47786,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47640,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47794,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 357)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark357
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47641,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47796,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47646,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47782,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1518)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47610,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47797,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47633,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47789,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1518)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19456
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19488


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47642,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47795,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1516)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47809,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47821,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47751,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47829,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove787),
      (EN.Certificate.SharedKeys.v47802,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47831,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47832,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47758,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47813,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47753,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47833,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47824,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 342) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark342
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47756,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove790),
      (EN.Certificate.SharedKeys.v47830,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 343)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43585,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove774),
      (EN.Certificate.SharedKeys.v47739,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43588,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove771),
      (EN.Certificate.SharedKeys.v47748,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43590,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove771),
      (EN.Certificate.SharedKeys.v47749,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43586,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove771),
      (EN.Certificate.SharedKeys.v47750,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43588,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove773),
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43590,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove773),
      (EN.Certificate.SharedKeys.v47747,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1507)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47627,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47778,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1517)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47645,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47779,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1517)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 358)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark358
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47655,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47780,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1522)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47613,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47783,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1521)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47638,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47781,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1517)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47650,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47782,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1517)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47807,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47742,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47808,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47752,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47809,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47740,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove787),
      (EN.Certificate.SharedKeys.v47800,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47816,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47755,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47817,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47753,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47811,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47758,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47818,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove787),
      (EN.Certificate.SharedKeys.v47812,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19488
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives1952


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 255)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark255
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26388,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33772,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 256)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark256
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26392,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33773,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 257)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark257
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26391,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33774,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 258)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark258
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26390,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33775,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 259)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark259
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26389,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 260)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark260
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template84 [
      (EN.Certificate.SharedKeys.v26393,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove352),
      (EN.Certificate.SharedKeys.v33770,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove994)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 261)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark261
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27119,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34196,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 262)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark262
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27130,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34208,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 263)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part010.mark263
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27132,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34209,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 264)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark264
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27131,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34210,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 265)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark265
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27134,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34216,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 266)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark266
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27137,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34217,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 267)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark267
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27136,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34218,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 268)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark268
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27135,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34212,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 269)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark269
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27139,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34219,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 270)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark270
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27138,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34213,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 271)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark271
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template85 [
      (EN.Certificate.SharedKeys.v27140,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove356),
      (EN.Certificate.SharedKeys.v34214,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1001)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 272)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark272
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27240,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34301,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 273)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark273
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27247,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34313,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 274)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark274
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27250,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34314,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 275)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark275
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27249,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34315,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 276)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark276
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27248,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34288,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 277)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark277
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27252,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34321,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 278)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark278
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27255,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34322,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 279)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark279
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27254,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34323,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 280)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark280
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27253,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34317,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 281)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark281
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27257,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34324,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 282)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark282
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27256,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34318,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 283)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark283
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0002.template86 [
      (EN.Certificate.SharedKeys.v27258,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0002.maskMove357),
      (EN.Certificate.SharedKeys.v34319,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0007.maskMove1002)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 284)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark284
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0003.template105 [
      (EN.Certificate.SharedKeys.v26229,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v33664,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0008.maskMove1096)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 285)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark285
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0003.template105 [
      (EN.Certificate.SharedKeys.v26246,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v33685,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0008.maskMove1096)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 11) (blockIndex 286)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part000.mark11
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part011.mark286
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0003.template105 [
      (EN.Certificate.SharedKeys.v26219,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v33675,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0008.maskMove1096)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives1952
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.Representatives19520


open EN.Certificate.ReplayGluingRows.Block347

/-- Consecutive flag-pair orbit witness entries, part 0. -/
noncomputable def representativesPartChunk0 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 343) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark343
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47755,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove787),
      (EN.Certificate.SharedKeys.v47813,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1530)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 344)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43594,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47771,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 345)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark345
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43596,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47772,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43598,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47774,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43592,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47761,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43595,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 349)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark349
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43597,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1511)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43599,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47773,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 352)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark352
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47615,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove778),
      (EN.Certificate.SharedKeys.v47790,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 353)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark353
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47619,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47791,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 354)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark354
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47623,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47792,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 359)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark359
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47608,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47793,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1519)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 360)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark360
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47617,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47790,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1522)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 361)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark361
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47621,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47791,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1522)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 362)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark362
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template407 [
      (EN.Certificate.SharedKeys.v47625,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove779),
      (EN.Certificate.SharedKeys.v47792,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1522)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 363)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark363
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47814,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 364)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark364
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47744,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47825,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 365)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark365
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove789),
      (EN.Certificate.SharedKeys.v47826,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1529)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 366)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark366
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47754,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47831,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 367)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark367
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47746,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove787),
      (EN.Certificate.SharedKeys.v47803,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)])
]

/-- Consecutive flag-pair orbit witness entries, part 1. -/
noncomputable def representativesPartChunk1 : List (WitnessPack346350.Entry
      (VerifiedFlagAction.Representative block root flagsPresent)) :=
  [
  WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 368)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark368
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47765,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47834,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 369)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark369
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47835,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 370)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark370
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47767,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47836,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 371)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark371
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47814,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 372)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark372
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47760,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47840,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1528)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 373)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark373
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47766,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47825,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 374)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark374
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47768,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove788),
      (EN.Certificate.SharedKeys.v47826,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1533)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 344) (blockIndex 375)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark344
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part015.mark375
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template408 [
      (EN.Certificate.SharedKeys.v47769,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove786),
      (EN.Certificate.SharedKeys.v47831,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1532)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 346) (blockIndex 346)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43600,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47775,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 346) (blockIndex 347)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark347
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43593,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove769),
      (EN.Certificate.SharedKeys.v47763,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1509)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 346) (blockIndex 348)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark348
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43599,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove772),
      (EN.Certificate.SharedKeys.v47770,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1510)]),
    WitnessPack346350.defer (PageWitness.representative block root rootTree flagsPresent
      (blockIndex 346) (blockIndex 350)
    EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark346
      EN.Certificate.ReplayFlagActions.Block347.FlagMarks.Part014.mark350
      EN.Certificate.ReplayFlagActions.Block347.Templates.Part0012.template406 [
      (EN.Certificate.SharedKeys.v43601,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0006.maskMove770),
      (EN.Certificate.SharedKeys.v47774,
      EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011.maskMove1508)])
]

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  WitnessPack346350.build (representativesPartChunk0 ++ representativesPartChunk1) (by
      checked_rfl)

end EN.Certificate.ReplayFlagActions.Block347.Representatives19520
end
end
end
