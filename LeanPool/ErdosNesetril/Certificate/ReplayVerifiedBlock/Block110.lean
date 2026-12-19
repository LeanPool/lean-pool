/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block110.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock110FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock110MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock110TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock110.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock110.B0005
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block110.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block110Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock

/-! Check gluing witnesses and assemble the verified table for block 110. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block110.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block110.Representatives -/
section
/- EN.Certificate.ReplayFlagActions.Block110.Representatives2304.Proofs -/
section
namespace EN.Certificate.ReplayFlagActions.Block110.Representatives2304


open EN.Certificate.ReplayGluingRows.Block110

/-- The serialized canonical patterns for active graph mask 2304. -/
noncomputable def keys2304 : List PatternKey := [⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2304. -/
noncomputable def witnesses2304 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15596,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove224),
    (EN.Certificate.SharedKeys.v15828,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove425)]

theorem rep2304 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 126) =
    some keys2304 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 126)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2304
        keys2304 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2304. -/
noncomputable def representative2304 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 126), keys2304, rep2304⟩

/-- The serialized canonical patterns for active graph mask 2305. -/
noncomputable def keys2305 : List PatternKey := [⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2305. -/
noncomputable def witnesses2305 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15645,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove222),
    (EN.Certificate.SharedKeys.v15879,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove423)]

theorem rep2305 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 127) =
    some keys2305 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 127)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark127
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2305
        keys2305 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark127
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2305. -/
noncomputable def representative2305 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 127), keys2305, rep2305⟩

/-- The serialized canonical patterns for active graph mask 2306. -/
noncomputable def keys2306 : List PatternKey := [⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2306. -/
noncomputable def witnesses2306 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15663,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove223),
    (EN.Certificate.SharedKeys.v15884,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove425)]

theorem rep2306 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 128) =
    some keys2306 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 128)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark128
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2306
        keys2306 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark128
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2306. -/
noncomputable def representative2306 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 128), keys2306, rep2306⟩

/-- The serialized canonical patterns for active graph mask 2307. -/
noncomputable def keys2307 : List PatternKey := [⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2307. -/
noncomputable def witnesses2307 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15688,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove222),
    (EN.Certificate.SharedKeys.v15868,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove427)]

theorem rep2307 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 129) =
    some keys2307 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 129)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2307
        keys2307 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2307. -/
noncomputable def representative2307 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 129), keys2307, rep2307⟩

/-- The serialized canonical patterns for active graph mask 2308. -/
noncomputable def keys2308 : List PatternKey := [⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2308. -/
noncomputable def witnesses2308 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15645,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove224),
    (EN.Certificate.SharedKeys.v15861,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove430)]

theorem rep2308 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 130) =
    some keys2308 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 130)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2308
        keys2308 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2308. -/
noncomputable def representative2308 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 130), keys2308, rep2308⟩

/-- The serialized canonical patterns for active graph mask 2309. -/
noncomputable def keys2309 : List PatternKey := [⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2309. -/
noncomputable def witnesses2309 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15663,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove225),
    (EN.Certificate.SharedKeys.v15868,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove431)]

theorem rep2309 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 113,
    blockIndex 131) =
    some keys2309 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 113) (blockIndex 131)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 witnesses2309
        keys2309 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part004.mark113
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template123 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2309. -/
noncomputable def representative2309 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 113, blockIndex 131), keys2309, rep2309⟩

/-- The serialized canonical patterns for active graph mask 2310. -/
noncomputable def keys2310 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2310. -/
noncomputable def witnesses2310 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15819,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15887,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2310 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 123,
    blockIndex 123) =
    some keys2310 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 123) (blockIndex 123)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2310
        keys2310 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2310. -/
noncomputable def representative2310 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 123, blockIndex 123), keys2310, rep2310⟩

/-- The serialized canonical patterns for active graph mask 2311. -/
noncomputable def keys2311 : List PatternKey := [⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2311. -/
noncomputable def witnesses2311 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15822,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15896,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2311 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 123,
    blockIndex 124) =
    some keys2311 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 123) (blockIndex 124)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2311
        keys2311 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2311. -/
noncomputable def representative2311 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 123, blockIndex 124), keys2311, rep2311⟩

/-- The serialized canonical patterns for active graph mask 2312. -/
noncomputable def keys2312 : List PatternKey := [⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2312. -/
noncomputable def witnesses2312 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15822,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove229),
    (EN.Certificate.SharedKeys.v15891,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove433)]

theorem rep2312 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 123,
    blockIndex 126) =
    some keys2312 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 123) (blockIndex 126)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2312
        keys2312 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2312. -/
noncomputable def representative2312 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 123, blockIndex 126), keys2312, rep2312⟩

/-- The serialized canonical patterns for active graph mask 2313. -/
noncomputable def keys2313 : List PatternKey := [⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2313. -/
noncomputable def witnesses2313 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15828,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove227),
    (EN.Certificate.SharedKeys.v15905,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove433)]

theorem rep2313 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 123,
    blockIndex 130) =
    some keys2313 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 123) (blockIndex 130)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2313
        keys2313 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark123
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2313. -/
noncomputable def representative2313 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 123, blockIndex 130), keys2313, rep2313⟩

/-- The serialized canonical patterns for active graph mask 2314. -/
noncomputable def keys2314 : List PatternKey := [⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2314. -/
noncomputable def witnesses2314 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15832,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15911,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2314 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 124) =
    some keys2314 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 124)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2314
        keys2314 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2314. -/
noncomputable def representative2314 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 124), keys2314, rep2314⟩

/-- The serialized canonical patterns for active graph mask 2315. -/
noncomputable def keys2315 : List PatternKey := [⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2315. -/
noncomputable def witnesses2315 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15838,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15916,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2315 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 125) =
    some keys2315 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 125)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark125
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2315
        keys2315 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark125
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2315. -/
noncomputable def representative2315 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 125), keys2315, rep2315⟩

/-- The serialized canonical patterns for active graph mask 2316. -/
noncomputable def keys2316 : List PatternKey := [⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2316. -/
noncomputable def witnesses2316 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15843,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove227),
    (EN.Certificate.SharedKeys.v15896,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove435)]

theorem rep2316 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 126) =
    some keys2316 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 126)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2316
        keys2316 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2316. -/
noncomputable def representative2316 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 126), keys2316, rep2316⟩

/-- The serialized canonical patterns for active graph mask 2317. -/
noncomputable def keys2317 : List PatternKey := [⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2317. -/
noncomputable def witnesses2317 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15848,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15920,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2317 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 127) =
    some keys2317 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 127)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark127
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2317
        keys2317 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark127
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2317. -/
noncomputable def representative2317 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 127), keys2317, rep2317⟩

/-- The serialized canonical patterns for active graph mask 2318. -/
noncomputable def keys2318 : List PatternKey := [⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2318. -/
noncomputable def witnesses2318 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15853,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15925,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove432)]

theorem rep2318 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 128) =
    some keys2318 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 128)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark128
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2318
        keys2318 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark128
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2318. -/
noncomputable def representative2318 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 128), keys2318, rep2318⟩

/-- The serialized canonical patterns for active graph mask 2319. -/
noncomputable def keys2319 : List PatternKey := [⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2319. -/
noncomputable def witnesses2319 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15857,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove227),
    (EN.Certificate.SharedKeys.v15905,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove438)]

theorem rep2319 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 129) =
    some keys2319 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 129)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2319
        keys2319 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2319. -/
noncomputable def representative2319 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 129), keys2319, rep2319⟩

/-- The serialized canonical patterns for active graph mask 2320. -/
noncomputable def keys2320 : List PatternKey := [⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2320. -/
noncomputable def witnesses2320 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15861,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove227),
    (EN.Certificate.SharedKeys.v15920,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove435)]

theorem rep2320 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 130) =
    some keys2320 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 130)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2320
        keys2320 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2320. -/
noncomputable def representative2320 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 130), keys2320, rep2320⟩

/-- The serialized canonical patterns for active graph mask 2321. -/
noncomputable def keys2321 : List PatternKey := [⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2321. -/
noncomputable def witnesses2321 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15868,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove227),
    (EN.Certificate.SharedKeys.v15925,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove435)]

theorem rep2321 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 124,
    blockIndex 131) =
    some keys2321 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 124) (blockIndex 131)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2321
        keys2321 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark124
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2321. -/
noncomputable def representative2321 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 124, blockIndex 131), keys2321, rep2321⟩

/-- The serialized canonical patterns for active graph mask 2322. -/
noncomputable def keys2322 : List PatternKey := [⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2322. -/
noncomputable def witnesses2322 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15838,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove228),
    (EN.Certificate.SharedKeys.v15891,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove437)]

theorem rep2322 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 126,
    blockIndex 126) =
    some keys2322 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 126) (blockIndex 126)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2322
        keys2322 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2322. -/
noncomputable def representative2322 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 126, blockIndex 126), keys2322, rep2322⟩

/-- The serialized canonical patterns for active graph mask 2323. -/
noncomputable def keys2323 : List PatternKey := [⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2323. -/
noncomputable def witnesses2323 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15853,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove228),
    (EN.Certificate.SharedKeys.v15902,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove434)]

theorem rep2323 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 126,
    blockIndex 129) =
    some keys2323 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 126) (blockIndex 129)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2323
        keys2323 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark129
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2323. -/
noncomputable def representative2323 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 126, blockIndex 129), keys2323, rep2323⟩

/-- The serialized canonical patterns for active graph mask 2324. -/
noncomputable def keys2324 : List PatternKey := [⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2324. -/
noncomputable def witnesses2324 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15868,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove228),
    (EN.Certificate.SharedKeys.v15905,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove436)]

theorem rep2324 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 126,
    blockIndex 130) =
    some keys2324 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 126) (blockIndex 130)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2324
        keys2324 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark126
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2324. -/
noncomputable def representative2324 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 126, blockIndex 130), keys2324, rep2324⟩

/-- The serialized canonical patterns for active graph mask 2325. -/
noncomputable def keys2325 : List PatternKey := [⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2325. -/
noncomputable def witnesses2325 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15879,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15920,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove439)]

theorem rep2325 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 130,
    blockIndex 130) =
    some keys2325 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 130) (blockIndex 130)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2325
        keys2325 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2325. -/
noncomputable def representative2325 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 130, blockIndex 130), keys2325, rep2325⟩

/-- The serialized canonical patterns for active graph mask 2326. -/
noncomputable def keys2326 : List PatternKey := [⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 2326. -/
noncomputable def witnesses2326 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v15884,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0001.maskMove226),
    (EN.Certificate.SharedKeys.v15925,
    EN.Certificate.ReplayFlagActions.Block110.MaskMoves.Part0003.maskMove439)]

theorem rep2326 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 130,
    blockIndex 131) =
    some keys2326 := by
  have h : checkedMarkGluingCellOK block root (blockIndex 130) (blockIndex 131)
      EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
        EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
        EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 witnesses2326
        keys2326 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := checkedMarkGluingCellOK_sound block root rootTree _ _
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark130
    EN.Certificate.ReplayFlagActions.Block110.FlagMarks.Part005.mark131
    EN.Certificate.ReplayFlagActions.Block110.Templates.Part0003.template124 _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 2326. -/
noncomputable def representative2326 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 130, blockIndex 131), keys2326, rep2326⟩

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  #[representative2304, representative2305, representative2306, representative2307,
    representative2308, representative2309, representative2310, representative2311,
    representative2312, representative2313, representative2314, representative2315,
    representative2316, representative2317, representative2318, representative2319,
    representative2320, representative2321, representative2322, representative2323,
    representative2324, representative2325, representative2326]

end EN.Certificate.ReplayFlagActions.Block110.Representatives2304
end

/- EN.Certificate.ReplayFlagActions.Block110.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block110



open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (#[Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart,
    Representatives0192.representativesPart, Representatives0224.representativesPart,
    Representatives0256.representativesPart, Representatives0288.representativesPart,
    Representatives0320.representativesPart, Representatives0352.representativesPart,
    Representatives0384.representativesPart, Representatives0416.representativesPart,
    Representatives0448.representativesPart, Representatives0480.representativesPart,
    Representatives0512.representativesPart, Representatives0544.representativesPart,
    Representatives0576.representativesPart, Representatives0608.representativesPart,
    Representatives0640.representativesPart, Representatives0672.representativesPart,
    Representatives0704.representativesPart, Representatives0736.representativesPart,
    Representatives0768.representativesPart, Representatives0800.representativesPart,
    Representatives0832.representativesPart, Representatives0864.representativesPart,
    Representatives0896.representativesPart, Representatives0928.representativesPart,
    Representatives0960.representativesPart, Representatives0992.representativesPart,
    Representatives1024.representativesPart, Representatives1056.representativesPart,
    Representatives1088.representativesPart, Representatives1120.representativesPart,
    Representatives1152.representativesPart, Representatives1184.representativesPart,
    Representatives1216.representativesPart, Representatives1248.representativesPart,
    Representatives1280.representativesPart, Representatives1312.representativesPart,
    Representatives1344.representativesPart, Representatives1376.representativesPart,
    Representatives1408.representativesPart, Representatives1440.representativesPart,
    Representatives1472.representativesPart, Representatives1504.representativesPart,
    Representatives1536.representativesPart, Representatives1568.representativesPart,
    Representatives1600.representativesPart, Representatives1632.representativesPart,
    Representatives1664.representativesPart, Representatives1696.representativesPart,
    Representatives1728.representativesPart, Representatives1760.representativesPart,
    Representatives1792.representativesPart, Representatives1824.representativesPart,
    Representatives1856.representativesPart, Representatives1888.representativesPart,
    Representatives1920.representativesPart, Representatives1952.representativesPart,
    Representatives1984.representativesPart, Representatives2016.representativesPart,
    Representatives2048.representativesPart, Representatives2080.representativesPart,
    Representatives2112.representativesPart, Representatives2144.representativesPart,
    Representatives2176.representativesPart, Representatives2208.representativesPart,
    Representatives2240.representativesPart, Representatives2272.representativesPart,
    Representatives2304.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block110
end
end
end

/- EN.Certificate.ReplayFlagActions.Block110.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block110



open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction


theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := Representatives0000.representativesPart
  coordinates := points0000
  checked := coordinatesOfList Representatives0000.representativesPart points0000 (by checked_rfl)
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := points0032
  checked := coordinatesOfList Representatives0032.representativesPart points0032 (by checked_rfl)
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := points0064
  checked := coordinatesOfList Representatives0064.representativesPart points0064 (by checked_rfl)
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := points0096
  checked := coordinatesOfList Representatives0096.representativesPart points0096 (by checked_rfl)
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := points0128
  checked := coordinatesOfList Representatives0128.representativesPart points0128 (by checked_rfl)
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := points0160
  checked := coordinatesOfList Representatives0160.representativesPart points0160 (by checked_rfl)
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := points0192
  checked := coordinatesOfList Representatives0192.representativesPart points0192 (by checked_rfl)
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := points0224
  checked := coordinatesOfList Representatives0224.representativesPart points0224 (by checked_rfl)
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := points0256
  checked := coordinatesOfList Representatives0256.representativesPart points0256 (by checked_rfl)
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := points0288
  checked := coordinatesOfList Representatives0288.representativesPart points0288 (by checked_rfl)
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := points0320
  checked := coordinatesOfList Representatives0320.representativesPart points0320 (by checked_rfl)
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := points0352
  checked := coordinatesOfList Representatives0352.representativesPart points0352 (by checked_rfl)
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := points0384
  checked := coordinatesOfList Representatives0384.representativesPart points0384 (by checked_rfl)
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := points0416
  checked := coordinatesOfList Representatives0416.representativesPart points0416 (by checked_rfl)
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := points0448
  checked := coordinatesOfList Representatives0448.representativesPart points0448 (by checked_rfl)
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := points0480
  checked := coordinatesOfList Representatives0480.representativesPart points0480 (by checked_rfl)
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := points0512
  checked := coordinatesOfList Representatives0512.representativesPart points0512 (by checked_rfl)
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := points0544
  checked := coordinatesOfList Representatives0544.representativesPart points0544 (by checked_rfl)
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := points0576
  checked := coordinatesOfList Representatives0576.representativesPart points0576 (by checked_rfl)
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := points0608
  checked := coordinatesOfList Representatives0608.representativesPart points0608 (by checked_rfl)
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := points0640
  checked := coordinatesOfList Representatives0640.representativesPart points0640 (by checked_rfl)
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := points0672
  checked := coordinatesOfList Representatives0672.representativesPart points0672 (by checked_rfl)
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := points0704
  checked := coordinatesOfList Representatives0704.representativesPart points0704 (by checked_rfl)
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := points0736
  checked := coordinatesOfList Representatives0736.representativesPart points0736 (by checked_rfl)
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := points0768
  checked := coordinatesOfList Representatives0768.representativesPart points0768 (by checked_rfl)
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := points0800
  checked := coordinatesOfList Representatives0800.representativesPart points0800 (by checked_rfl)
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := points0832
  checked := coordinatesOfList Representatives0832.representativesPart points0832 (by checked_rfl)
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := points0864
  checked := coordinatesOfList Representatives0864.representativesPart points0864 (by checked_rfl)
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := points0896
  checked := coordinatesOfList Representatives0896.representativesPart points0896 (by checked_rfl)
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := points0928
  checked := coordinatesOfList Representatives0928.representativesPart points0928 (by checked_rfl)
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := points0960
  checked := coordinatesOfList Representatives0960.representativesPart points0960 (by checked_rfl)
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := points0992
  checked := coordinatesOfList Representatives0992.representativesPart points0992 (by checked_rfl)
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := points1024
  checked := coordinatesOfList Representatives1024.representativesPart points1024 (by checked_rfl)
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := points1056
  checked := coordinatesOfList Representatives1056.representativesPart points1056 (by checked_rfl)
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := points1088
  checked := coordinatesOfList Representatives1088.representativesPart points1088 (by checked_rfl)
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := points1120
  checked := coordinatesOfList Representatives1120.representativesPart points1120 (by checked_rfl)
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := points1152
  checked := coordinatesOfList Representatives1152.representativesPart points1152 (by checked_rfl)
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := points1184
  checked := coordinatesOfList Representatives1184.representativesPart points1184 (by checked_rfl)
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := points1216
  checked := coordinatesOfList Representatives1216.representativesPart points1216 (by checked_rfl)
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := points1248
  checked := coordinatesOfList Representatives1248.representativesPart points1248 (by checked_rfl)
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := points1280
  checked := coordinatesOfList Representatives1280.representativesPart points1280 (by checked_rfl)
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := points1312
  checked := coordinatesOfList Representatives1312.representativesPart points1312 (by checked_rfl)
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := points1344
  checked := coordinatesOfList Representatives1344.representativesPart points1344 (by checked_rfl)
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := points1376
  checked := coordinatesOfList Representatives1376.representativesPart points1376 (by checked_rfl)
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := points1408
  checked := coordinatesOfList Representatives1408.representativesPart points1408 (by checked_rfl)
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := points1440
  checked := coordinatesOfList Representatives1440.representativesPart points1440 (by checked_rfl)
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := points1472
  checked := coordinatesOfList Representatives1472.representativesPart points1472 (by checked_rfl)
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := points1504
  checked := coordinatesOfList Representatives1504.representativesPart points1504 (by checked_rfl)
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := points1536
  checked := coordinatesOfList Representatives1536.representativesPart points1536 (by checked_rfl)
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := points1568
  checked := coordinatesOfList Representatives1568.representativesPart points1568 (by checked_rfl)
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := points1600
  checked := coordinatesOfList Representatives1600.representativesPart points1600 (by checked_rfl)
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := points1632
  checked := coordinatesOfList Representatives1632.representativesPart points1632 (by checked_rfl)
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := points1664
  checked := coordinatesOfList Representatives1664.representativesPart points1664 (by checked_rfl)
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := points1696
  checked := coordinatesOfList Representatives1696.representativesPart points1696 (by checked_rfl)
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := points1728
  checked := coordinatesOfList Representatives1728.representativesPart points1728 (by checked_rfl)
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := points1760
  checked := coordinatesOfList Representatives1760.representativesPart points1760 (by checked_rfl)
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := points1792
  checked := coordinatesOfList Representatives1792.representativesPart points1792 (by checked_rfl)
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := points1824
  checked := coordinatesOfList Representatives1824.representativesPart points1824 (by checked_rfl)
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := points1856
  checked := coordinatesOfList Representatives1856.representativesPart points1856 (by checked_rfl)
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := points1888
  checked := coordinatesOfList Representatives1888.representativesPart points1888 (by checked_rfl)
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := points1920
  checked := coordinatesOfList Representatives1920.representativesPart points1920 (by checked_rfl)
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := points1952
  checked := coordinatesOfList Representatives1952.representativesPart points1952 (by checked_rfl)
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := points1984
  checked := coordinatesOfList Representatives1984.representativesPart points1984 (by checked_rfl)
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := points2016
  checked := coordinatesOfList Representatives2016.representativesPart points2016 (by checked_rfl)
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := points2048
  checked := coordinatesOfList Representatives2048.representativesPart points2048 (by checked_rfl)
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := points2080
  checked := coordinatesOfList Representatives2080.representativesPart points2080 (by checked_rfl)
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := points2112
  checked := coordinatesOfList Representatives2112.representativesPart points2112 (by checked_rfl)
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := points2144
  checked := coordinatesOfList Representatives2144.representativesPart points2144 (by checked_rfl)
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := points2176
  checked := coordinatesOfList Representatives2176.representativesPart points2176 (by checked_rfl)
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := points2208
  checked := coordinatesOfList Representatives2208.representativesPart points2208 (by checked_rfl)
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := points2240
  checked := coordinatesOfList Representatives2240.representativesPart points2240 (by checked_rfl)
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := points2272
  checked := coordinatesOfList Representatives2272.representativesPart points2272 (by checked_rfl)
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := points2304
  checked := coordinatesOfList Representatives2304.representativesPart points2304 (by checked_rfl)

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152, page1184, page1216, page1248, page1280, page1312, page1344, page1376, page1408,
    page1440, page1472, page1504, page1536, page1568, page1600, page1632, page1664, page1696,
    page1728, page1760, page1792, page1824, page1856, page1888, page1920, page1952, page1984,
    page2016, page2048, page2080, page2112, page2144, page2176, page2208, page2240, page2272,
    page2304]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  simp only [numericPages, representativePages, List.map_toArray, List.map_cons, List.map_nil]
  rfl

end EN.Certificate.ReplayFlagActions.Block110
end
end
end

/- EN.Certificate.ReplayFlagActions.Block110.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block110.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block110



open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "393633036338122664953299344725560741086313972875288980265074585689754\
    3445176264453263079192770815823485528534840387863819114319921878772624020378392322161543\
    4787276278595779516492492034962223497125599101689584252137251155466871861085148495469153\
    8643703084513629278999020462664016301621760991666036657420927841083654656")
    ,
    (certificateNumeral% "396637145153752243912794843147165153243869821836032474634375187218809\
    2740403488239085682351424999370713384916748083099366776131828702180394861318226831010124\
    8389055461702174139986888293586768254143321983147226512649002380123476405241751095419847\
    6124545002882538048494352571216719750564571744450619643679380225795556096")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (0 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (1 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (2 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (3 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (4 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (5 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (6 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (7 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (8 : Fin ((132 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((132 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 132,
    packedImage 8 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g
  · exact packedPart3 g
  · exact packedPart4 g
  · exact packedPart5 g
  · exact packedPart6 g
  · exact packedPart7 g
  · exact packedPart8 g

end EN.Certificate.ReplayFlagActions.Block110
end

/- EN.Certificate.ReplayFlagActions.Block110.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block110


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 36 then (if q < 18 then (if q < 9 then (if q < 4 then (if q < 2 then (if q < 1 then
    points0000 else points0032) else (if q < 3 then points0064 else points0096)) else (if q < 6
    then (if q < 5 then points0128 else points0160) else (if q < 7 then points0192 else (if q <
    8 then points0224 else points0256)))) else (if q < 13 then (if q < 11 then (if q < 10 then
    points0288 else points0320) else (if q < 12 then points0352 else points0384)) else (if q <
    15 then (if q < 14 then points0416 else points0448) else (if q < 16 then points0480 else (if
    q < 17 then points0512 else points0544))))) else (if q < 27 then (if q < 22 then (if q < 20
    then (if q < 19 then points0576 else points0608) else (if q < 21 then points0640 else
    points0672)) else (if q < 24 then (if q < 23 then points0704 else points0736) else (if q <
    25 then points0768 else (if q < 26 then points0800 else points0832)))) else (if q < 31 then
    (if q < 29 then (if q < 28 then points0864 else points0896) else (if q < 30 then points0928
    else points0960)) else (if q < 33 then (if q < 32 then points0992 else points1024) else (if
    q < 34 then points1056 else (if q < 35 then points1088 else points1120)))))) else (if q < 54
    then (if q < 45 then (if q < 40 then (if q < 38 then (if q < 37 then points1152 else
    points1184) else (if q < 39 then points1216 else points1248)) else (if q < 42 then (if q <
    41 then points1280 else points1312) else (if q < 43 then points1344 else (if q < 44 then
    points1376 else points1408)))) else (if q < 49 then (if q < 47 then (if q < 46 then
    points1440 else points1472) else (if q < 48 then points1504 else points1536)) else (if q <
    51 then (if q < 50 then points1568 else points1600) else (if q < 52 then points1632 else (if
    q < 53 then points1664 else points1696))))) else (if q < 63 then (if q < 58 then (if q < 56
    then (if q < 55 then points1728 else points1760) else (if q < 57 then points1792 else
    points1824)) else (if q < 60 then (if q < 59 then points1856 else points1888) else (if q <
    61 then points1920 else (if q < 62 then points1952 else points1984)))) else (if q < 68 then
    (if q < 65 then (if q < 64 then points2016 else points2048) else (if q < 66 then points2080
    else (if q < 67 then points2112 else points2144))) else (if q < 70 then (if q < 69 then
    points2176 else points2208) else (if q < 71 then points2240 else (if q < 72 then points2272
    else points2304)))))))

theorem coordinatePage_table : (List.range 73).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 73 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 73
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block110

section
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:0;1:1;1:10;2:;3:;4:;5:;4:0;5:0;6:;\
    7:;8:;7:0;8:0;2:1;3:1;7:1;8:1;7:10;8:10;4:1;5:1;4:10;5:10;6:1;9:;10:;10:0;11:;10:1;10:10;1\
    1:1;12:;13:;14:;15:;16:;17:;14:1;15:1;16:1;17:1;18:;19:;20:;21:;22:;23:;24:;25:;19:1;23:1;\
    24:1;20:1;21:1;22:1;25:1;26:;27:;28:;29:;27:1;28:1;29:1;30:;12:0;13:0;16:0;17:0;14:0;15:0;\
    16:10;17:10;14:10;15:10;18:0;19:0;21:0;20:0;22:0;24:0;23:0;25:0;19:10;24:10;23:10;21:10;20\
    :10;22:10;25:10;26:0;28:0;27:0;29:0;28:10;27:10;29:10;30:0;31:;32:;32:0;32:1;32:10;33:;33:\
    0;34:;35:;35:0;36:;37:;37:0;38:;38:0;34:1;37:1;37:10;35:1;35:10;36:1;38:1;38:10;39:;40:;40\
    :0;41:;40:1;40:10;41:1;42:;42:0"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 0

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 132) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 132, RouteRow000Check j :=
  Scan000325.checkRow (w := 132) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "43:;44:;45:;46:;47:;48:;49:;50:;51:;52:;53\
    :;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:;\
    76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:;98\
    :;99:;100:;101:;102:;103:;104:;105:;106:;107:;108:;109:;110:;111:;112:;113:;114:;115:;116:\
    \x3b117:;118:;119:;120:;121:;122:;123:;124:;125:;126:;127:;128:;129:;130:;131:;132:;133:;1\
    34:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;148:;149:;150:;151:;1\
    52:;153:;154:;155:;156:;157:;158:;159:;160:;161:;162:;163:;164:;165:;166:;167:;168:;169:;1\
    70:;171:;172:;173:"
/-- The recorded number of reversed routes for row 001. -/
def RouteRow001Reversals : ℕ := 0

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 131) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow001Reversals j.val == 1)
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 131, RouteRow001Check j :=
  Scan000325.checkRow (w := 131) RouteRow001 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow001Reversals j == 1)
    (1, 1 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "174:;175:;176:;177:;176:0;177:0;178:;179:;\
    180:;179:0;180:0;181:;182:;183:;184:;183:0;184:0;185:;186:;185:0;186:0;187:;188:;189:;189:\
    0;190:;191:;191:0;192:;193:;194:;195:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;20\
    6:;207:;208:;209:;210:;211:;212:;213:;214:;215:;216:;217:;218:;219:;220:;221:;222:;223:;22\
    4:;225:;193:0;194:0;197:0;198:0;195:0;196:0;201:0;202:0;199:0;200:0;203:0;204:0;206:0;205:\
    0;207:0;209:0;208:0;210:0;211:0;213:0;212:0;215:0;214:0;216:0;217:0;218:0;220:0;219:0;221:\
    0;223:0;222:0;224:0;225:0;226:;227:;227:0;228:;228:0;229:;229:0;230:;231:;231:0;232:;233:;\
    233:0;234:;234:0;235:;236:;236:0;237:;237:0;238:;239:;239:0;240:;241:;241:0;242:;243:;243:\
    0;244:;245:;245:0"
/-- The recorded number of reversed routes for row 005. -/
def RouteRow005Reversals : ℕ := 0

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 127) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow005Reversals j.val == 1)
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 127, RouteRow005Check j :=
  Scan000325.checkRow (w := 127) RouteRow005 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow005Reversals j == 1)
    (5, 5 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "246:;247:;248:;247:0;248:0;249:;250:;251:;\
    250:0;251:0;182:1;252:;253:;254:;253:0;254:0;255:;256:;255:0;256:0;257:;258:;259:;259:0;26\
    0:;261:;261:0;262:;263:;264:;265:;266:;267:;268:;269:;270:;271:;272:;273:;274:;275:;276:;2\
    77:;278:;279:;280:;281:;282:;283:;284:;285:;286:;287:;288:;289:;290:;291:;292:;293:;294:;2\
    95:;263:0;264:0;267:0;268:0;265:0;266:0;271:0;272:0;269:0;270:0;273:0;274:0;276:0;275:0;27\
    7:0;279:0;278:0;280:0;281:0;283:0;282:0;285:0;284:0;286:0;287:0;288:0;290:0;289:0;291:0;29\
    3:0;292:0;294:0;295:0;296:;297:;297:0;298:;298:0;299:;299:0;300:;301:;301:0;302:;303:;303:\
    0;304:;304:0;305:;306:;306:0;307:;307:0;308:;309:;309:0;310:;311:;311:0;312:;313:;313:0;31\
    4:;315:;315:0"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 1024

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 126) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 126, RouteRow006Check j :=
  Scan000325.checkRow (w := 126) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 6 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "316:;317:;318:;319:;320:;321:;322:;323:;32\
    4:;185:1;255:1;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;336:;337:;338:;339:;\
    340:;341:;342:;343:;344:;345:;346:;347:;348:;349:;350:;351:;352:;353:;354:;355:;356:;357:;\
    358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;370:;371:;372:;373:;374:;375:;\
    376:;377:;378:;379:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;\
    394:;395:;396:;397:;398:;399:;400:;401:;402:;403:;404:;405:;406:;407:;408:;409:;410:;411:;\
    412:;413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;\
    430:;431:;432:;433:;434:;435:;436:;437:;438:"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 1536

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 125) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 125, RouteRow007Check j :=
  Scan000325.checkRow (w := 125) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 7 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "439:;319:0;440:;441:;442:;443:;444:;445:;1\
    86:1;256:1;446:;447:;448:;449:;330:1;450:;332:10;451:;452:;453:;454:;455:;456:;457:;458:;4\
    59:;460:;461:;462:;463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;4\
    77:;478:;479:;480:;481:;482:;483:;484:;485:;486:;487:;488:;489:;490:;491:;492:;493:;494:;4\
    95:;496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;506:;507:;508:;509:;510:;511:;512:;5\
    13:;514:;515:;516:;517:;518:;519:;520:;521:;522:;523:;524:;525:;526:;527:;528:;529:;530:;5\
    31:;532:;533:;534:;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;5\
    49:;550:;551:;552:;553:;554:;555:;556:;557:"
/-- The recorded number of reversed routes for row 008. -/
def RouteRow008Reversals : ℕ := 82690

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 124) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow008Reversals j.val == 1)
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 124, RouteRow008Check j :=
  Scan000325.checkRow (w := 124) RouteRow008 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow008Reversals j == 1)
    (8, 8 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "558:;559:;560:;559:0;560:0;187:1;257:1;561:;56\
    2:;561:0;562:0;333:1;452:1;333:10;452:10;563:;564:;565:;565:0;566:;567:;567:0;568:;569:;570:;5\
    71:;572:;573:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;588:;589:;\
    590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;569:0;570:0;573:0;574:0;571:0;572:\
    0;577:0;578:0;575:0;576:0;579:0;580:0;582:0;581:0;583:0;585:0;584:0;586:0;587:0;589:0;588:0;59\
    1:0;590:0;592:0;593:0;594:0;596:0;595:0;597:0;599:0;598:0;600:0;601:0;602:;603:;603:0;604:;604\
    :0;605:;605:0;606:;607:;607:0;608:;609:;609:0;610:;610:0;611:;612:;612:0;613:;613:0;614:;615:;\
    615:0;616:;617:;617:0;618:;619:;619:0;620:;621:;621:0"
/-- The recorded number of reversed routes for row 011. -/
def RouteRow011Reversals : ℕ := 30816

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 121) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow011Reversals j.val == 1)
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 121, RouteRow011Check j :=
  Scan000325.checkRow (w := 121) RouteRow011 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow011Reversals j == 1)
    (11, 11 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "622:;623:;624:;625:;183:1;253:1;626:;627:;\
    628:;629:;325:1;446:1;327:10;448:10;561:1;630:;631:;632:;633:;634:;635:;636:;637:;638:;639\
    :;640:;641:;642:;643:;644:;645:;646:;647:;648:;649:;650:;651:;652:;653:;654:;655:;656:;657\
    :;658:;659:;660:;661:;662:;663:;664:;665:;666:;667:;668:;669:;670:;671:;672:;673:;674:;675\
    :;676:;677:;678:;679:;680:;681:;682:;683:;684:;685:;686:;687:;688:;689:;690:;691:;692:;693\
    :;694:;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;707:;708:;709:;710:;711\
    :;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;724:;725:;726:;727:;728:;729\
    :;730:;731:;732:;733:;734:"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 31792

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 120) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 120, RouteRow012Check j :=
  Scan000325.checkRow (w := 120) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 12 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "735:;625:0;736:;184:1;254:1;627:1;737:;629\
    :10;738:;326:1;447:1;328:10;449:10;562:1;739:;740:;741:;742:;743:;744:;745:;746:;747:;748:\
    \x3b749:;750:;751:;752:;753:;754:;755:;756:;757:;758:;759:;760:;761:;762:;763:;764:;765:;7\
    66:;767:;768:;769:;770:;771:;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;7\
    84:;785:;786:;787:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;798:;799:;800:;801:;8\
    02:;803:;804:;805:;806:;807:;808:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;8\
    20:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:;835:;836:;837:;8\
    38:;839:;840:;841:;842:;843:"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 16058

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 119) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 119, RouteRow013Check j :=
  Scan000325.checkRow (w := 119) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 13 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "844:;845:;845:0;846:;845:1;845:10;846:1;847:;8\
    48:;849:;850:;851:;852:;849:1;850:1;851:1;852:1;853:;854:;855:;856:;857:;858:;859:;860:;854:1;\
    858:1;859:1;855:1;856:1;857:1;860:1;861:;862:;863:;864:;862:1;863:1;864:1;865:;847:0;848:0;851\
    :0;852:0;849:0;850:0;851:10;852:10;849:10;850:10;853:0;854:0;856:0;855:0;857:0;859:0;858:0;860\
    :0;854:10;859:10;858:10;856:10;855:10;857:10;860:10;861:0;863:0;862:0;864:0;863:10;862:10;864:\
    10;865:0;866:;867:;867:0;867:1;867:10;868:;868:0;869:;870:;870:0;871:;872:;872:0;873:;873:0;86\
    9:1;872:1;872:10;870:1;870:10;871:1;873:1;873:10;874:;875:;875:0;876:;875:1;875:10;876:1;877:;\
    877:0"
/-- The recorded number of reversed routes for row 027. -/
def RouteRow027Reversals : ℕ := 0

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 105) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow027Reversals j.val == 1)
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 105, RouteRow027Check j :=
  Scan000325.checkRow (w := 105) RouteRow027 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow027Reversals j == 1)
    (27, 27 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "878:;879:;880:;881:;882:;883:;884:;885:;88\
    6:;887:;888:;889:;890:;891:;892:;893:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;90\
    4:;905:;906:;907:;908:;909:;910:;911:;912:;913:;914:;915:;916:;917:;918:;919:;920:;921:;92\
    2:;923:;924:;925:;926:;927:;928:;929:;930:;931:;932:;933:;934:;935:;936:;937:;938:;939:;94\
    0:;941:;942:;943:;944:;945:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;956:;957:;95\
    8:;959:;960:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;971:;972:;973:;974:;975:;97\
    6:;977:;978:;979:;980:;981:"
/-- The recorded number of reversed routes for row 028. -/
def RouteRow028Reversals : ℕ := 0

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 104) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow028Reversals j.val == 1)
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 104, RouteRow028Check j :=
  Scan000325.checkRow (w := 104) RouteRow028 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow028Reversals j == 1)
    (28, 28 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "982:;883:1;883:10;983:;984:;985:;986:;987:\
    \x3b988:;989:;990:;991:;992:;993:;994:;995:;996:;997:;998:;999:;1000:;1001:;1002:;1003:;10\
    04:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;1014:;1015:;1016:;984:0;985:0;98\
    8:0;989:0;986:0;987:0;992:0;993:0;990:0;991:0;994:0;995:0;997:0;996:0;998:0;1000:0;999:0;1\
    001:0;1002:0;1004:0;1003:0;1006:0;1005:0;1007:0;1008:0;1009:0;1011:0;1010:0;1012:0;1014:0;\
    1013:0;1015:0;1016:0;1017:;1018:;1018:0;1019:;1019:0;1020:;1020:0;1021:;1022:;1022:0;1023:\
    \x3b1024:;1024:0;1025:;1025:0;1026:;1027:;1027:0;1028:;1028:0;1029:;1030:;1030:0;1031:;103\
    2:;1032:0;1033:;1034:;1034:0;1035:;1036:;1036:0"
/-- The recorded number of reversed routes for row 030. -/
def RouteRow030Reversals : ℕ := 6

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 102) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow030Reversals j.val == 1)
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 102, RouteRow030Check j :=
  Scan000325.checkRow (w := 102) RouteRow030 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow030Reversals j == 1)
    (30, 30 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "1037:;1038:;1039:;1040:;1041:;1042:;1039:1;104\
    0:1;1041:1;1042:1;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1044:1;1048:1;1049:1;1045:1;\
    1046:1;1047:1;1050:1;1051:;1052:;1053:;1054:;1052:1;1053:1;1054:1;1055:;1056:;1057:;1058:;1059\
    :;1060:;1061:;1058:1;1059:1;1060:1;1061:1;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1063\
    :1;1067:1;1068:1;1064:1;1065:1;1066:1;1069:1;1070:;1071:;1072:;1073:;1071:1;1072:1;1073:1;1074\
    :;1075:;1076:;1077:;1076:1;1077:1;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1087:;\
    1080:1;1084:1;1085:1;1081:1;1082:1;1083:1;1086:1;1087:1;1088:;1089:;1090:;1091:;1089:1;1090:1;\
    1091:1;1092:;1093:"
/-- The recorded number of reversed routes for row 034. -/
def RouteRow034Reversals : ℕ := 0

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 98) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow034Reversals j.val == 1)
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 98, RouteRow034Check j :=
  Scan000325.checkRow (w := 98) RouteRow034 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow034Reversals j == 1)
    (34, 34 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "1094:;1095:;1096:;1097:;1098:;1095:1;1096:\
    1;1097:1;1098:1;1099:;1100:;1101:;1102:;1103:;1104:;1105:;1106:;1100:1;1104:1;1105:1;1101:\
    1;1102:1;1103:1;1106:1;1107:;1108:;1109:;1110:;1108:1;1109:1;1110:1;1111:;1057:0;1112:;111\
    3:;1114:;1115:;1116:;1113:1;1114:1;1115:1;1116:1;1117:;1118:;1119:;1120:;1121:;1122:;1123:\
    \x3b1124:;1118:1;1122:1;1123:1;1119:1;1120:1;1121:1;1124:1;1125:;1126:;1127:;1128:;1126:1;\
    1127:1;1128:1;1129:;1130:;1131:;1132:;1131:1;1132:1;1133:;1134:;1135:;1136:;1137:;1138:;11\
    39:;1140:;1141:;1142:;1135:1;1139:1;1140:1;1136:1;1137:1;1138:1;1141:1;1142:1;1143:;1144:;\
    1145:;1146:;1144:1;1145:1;1146:1;1147:;1148:"
/-- The recorded number of reversed routes for row 035. -/
def RouteRow035Reversals : ℕ := 4294967296

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 97) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow035Reversals j.val == 1)
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 97, RouteRow035Check j :=
  Scan000325.checkRow (w := 97) RouteRow035 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow035Reversals j == 1)
    (35, 35 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "1149:;1150:;1151:;1152:;1153:;1154:;1155:;1156\
    :;1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;11\
    72:;1173:;1174:;1175:;1176:;1177:;1178:;1179:;1060:0;1115:0;1180:;1181:;1182:;1183:;1184:;1185\
    :;1186:;1187:;1188:;1189:;1190:;1191:;1192:;1193:;1194:;1195:;1196:;1197:;1198:;1199:;1200:;12\
    01:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;1214:;1215:;1216:;\
    1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;1228:;1229:;1230:;1231:;1232\
    :;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;1241:;1242:"
/-- The recorded number of reversed routes for row 036. -/
def RouteRow036Reversals : ℕ := 6442450944

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 96) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow036Reversals j.val == 1)
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 96, RouteRow036Check j :=
  Scan000325.checkRow (w := 96) RouteRow036 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow036Reversals j == 1)
    (36, 36 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "1243:;1244:;1245:;1154:1;1246:;1247:;1248:;124\
    9:;1250:;1251:;1252:;1253:;1254:;1255:;1256:;1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1\
    265:;1266:;1267:;1268:;1269:;1270:;1271:;1061:0;1116:0;1272:;1273:;1183:0;1274:;1275:;1276:;11\
    87:10;1277:;1278:;1279:;1280:;1281:;1282:;1283:;1284:;1285:;1286:;1287:;1288:;1289:;1290:;1291\
    :;1292:;1293:;1294:;1295:;1296:;1297:;1298:;1299:;1300:;1301:;1302:;1303:;1304:;1305:;1306:;13\
    07:;1308:;1309:;1310:;1311:;1312:;1313:;1314:;1315:;1316:;1317:;1318:;1319:;1320:;1321:;1322:;\
    1323:;1324:;1325:;1326:;1327:;1328:;1329:;1330:;1331:;1332:"
/-- The recorded number of reversed routes for row 037. -/
def RouteRow037Reversals : ℕ := 295279001608

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 95) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow037Reversals j.val == 1)
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 95, RouteRow037Check j :=
  Scan000325.checkRow (w := 95) RouteRow037 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow037Reversals j == 1)
    (37, 37 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "1333:;1334:;1155:1;1247:1;1335:;1336:;1337:;13\
    38:;1339:;1340:;1341:;1342:;1343:;1344:;1345:;1346:;1347:;1348:;1349:;1350:;1351:;1352:;1353:;\
    1354:;1355:;1356:;1357:;1358:;1359:;1058:0;1113:0;1360:;1361:;1180:0;1272:0;1362:;1363:;1184:1\
    0;1275:10;1364:;1365:;1366:;1367:;1368:;1369:;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;\
    1378:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1390:;1391:;1392:;1393\
    :;1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;1403:;1404:;1405:;1406:;1407:;1408:;14\
    09:;1410:;1411:;1412:;1413:;1414:;1415:;1416:;1417:;1418:"
/-- The recorded number of reversed routes for row 038. -/
def RouteRow038Reversals : ℕ := 439697276940

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 94) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow038Reversals j.val == 1)
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 94, RouteRow038Check j :=
  Scan000325.checkRow (w := 94) RouteRow038 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow038Reversals j == 1)
    (38, 38 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "1419:;1156:1;1248:1;1336:1;1420:;1421:;142\
    2:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;1433:;1434:;1435:;1436:;143\
    7:;1438:;1439:;1440:;1441:;1442:;1443:;1059:0;1114:0;1361:0;1444:;1181:0;1273:0;1363:10;14\
    45:;1185:10;1276:10;1446:;1447:;1448:;1449:;1450:;1451:;1452:;1453:;1454:;1455:;1456:;1457\
    :;1458:;1459:;1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467:;1468:;1469:;1470:;1471:;1472\
    :;1473:;1474:;1475:;1476:;1477:;1478:;1479:;1480:;1481:;1482:;1483:;1484:;1485:;1486:;1487\
    :;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:"
/-- The recorded number of reversed routes for row 039. -/
def RouteRow039Reversals : ℕ := 238102249486

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 93) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow039Reversals j.val == 1)
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 93, RouteRow039Check j :=
  Scan000325.checkRow (w := 93) RouteRow039 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow039Reversals j == 1)
    (39, 39 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 2) := doubleRoutes% "1501:;1502:;1503:;1504:;1505:;1506:;1507:;1508\
    :;1502:1;1506:1;1507:1;1503:1;1504:1;1505:1;1508:1;1509:;1510:;1511:;1512:;1510:1;1511:1;1512:\
    1;1513:;1062:0;1117:0;1364:0;1446:0;1188:0;1278:0;1364:10;1446:10;1188:10;1278:10;1514:;1515:;\
    1516:;1517:;1518:;1519:;1520:;1521:;1515:1;1519:1;1520:1;1516:1;1517:1;1518:1;1521:1;1522:;152\
    3:;1524:;1525:;1523:1;1524:1;1525:1;1526:;1527:;1528:;1529:;1528:1;1529:1;1530:;1531:;1532:;15\
    33:;1534:;1535:;1536:;1537:;1538:;1539:;1532:1;1536:1;1537:1;1533:1;1534:1;1535:1;1538:1;1539:\
    1;1540:;1541:;1542:;1543:;1541:1;1542:1;1543:1;1544:;1545:"
/-- The recorded number of reversed routes for row 044. -/
def RouteRow044Reversals : ℕ := 8581545984

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 88) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow044Reversals j.val == 1)
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 88, RouteRow044Check j :=
  Scan000325.checkRow (w := 88) RouteRow044 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow044Reversals j == 1)
    (44, 44 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "1546:;1547:;1548:;1549:;1550:;1551:;1552:;\
    1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;1563:;1564:;1565:;1566:;1567:;\
    1063:0;1118:0;1365:0;1447:0;1189:0;1279:0;1372:10;1454:10;1196:10;1286:10;1515:0;1568:;156\
    9:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1579:;1580:;1581:;1582:;1583:;158\
    4:;1585:;1586:;1587:;1588:;1589:;1590:;1591:;1592:;1593:;1594:;1595:;1596:;1597:;1598:;159\
    9:;1600:;1601:;1602:;1603:;1604:;1605:;1606:;1607:;1608:;1609:;1610:;1611:;1612:;1613:;161\
    4:;1615:;1616:;1617:;1618:;1619:;1620:;1621:"
/-- The recorded number of reversed routes for row 045. -/
def RouteRow045Reversals : ℕ := 8585740288

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 87) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow045Reversals j.val == 1)
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 87, RouteRow045Check j :=
  Scan000325.checkRow (w := 87) RouteRow045 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow045Reversals j == 1)
    (45, 45 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "1622:;1623:;1624:;1625:;1626:;1627:;1556:1\
    \x3b1628:;1629:;1630:;1631:;1632:;1633:;1634:;1635:;1636:;1637:;1638:;1639:;1640:;1641:;10\
    65:0;1120:0;1367:0;1449:0;1191:0;1281:0;1376:10;1458:10;1200:10;1290:10;1517:0;1570:0;1642\
    :;1643:;1644:;1645:;1646:;1647:;1579:10;1648:;1649:;1650:;1651:;1652:;1653:;1654:;1655:;16\
    56:;1657:;1658:;1659:;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;16\
    71:;1672:;1673:;1674:;1675:;1676:;1677:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;16\
    86:;1687:;1688:;1689:;1690:;1691:;1692:;1693:"
/-- The recorded number of reversed routes for row 046. -/
def RouteRow046Reversals : ℕ := 558343651392

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 86) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow046Reversals j.val == 1)
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 86, RouteRow046Check j :=
  Scan000325.checkRow (w := 86) RouteRow046 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow046Reversals j == 1)
    (46, 46 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "1694:;1695:;1696:;1697:;1698:;1557:1;1699:\
    \x3b1700:;1631:1;1701:;1702:;1703:;1704:;1705:;1706:;1707:;1708:;1709:;1710:;1711:;1064:0;\
    1119:0;1366:0;1448:0;1190:0;1280:0;1375:10;1457:10;1199:10;1289:10;1516:0;1569:0;1712:;164\
    2:0;1713:;1714:;1715:;1716:;1578:10;1717:;1718:;1719:;1650:10;1720:;1721:;1722:;1723:;1724\
    :;1725:;1726:;1727:;1728:;1729:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739\
    :;1740:;1741:;1742:;1743:;1744:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754\
    :;1755:;1756:;1757:;1758:;1759:;1760:;1761:"
/-- The recorded number of reversed routes for row 047. -/
def RouteRow047Reversals : ℕ := 4685808271648

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 85) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow047Reversals j.val == 1)
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 85, RouteRow047Check j :=
  Scan000325.checkRow (w := 85) RouteRow047 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow047Reversals j == 1)
    (47, 47 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "1762:;1763:;1764:;1765:;1558:1;1766:;1767:\
    \x3b1632:1;1702:1;1768:;1769:;1770:;1771:;1772:;1773:;1774:;1775:;1776:;1777:;1066:0;1121:\
    0;1368:0;1450:0;1192:0;1282:0;1377:10;1459:10;1201:10;1291:10;1518:0;1571:0;1713:0;1644:0;\
    1778:;1779:;1780:;1781:;1580:10;1782:;1783:;1720:10;1652:10;1784:;1785:;1786:;1787:;1788:;\
    1789:;1790:;1791:;1792:;1793:;1794:;1795:;1796:;1797:;1798:;1799:;1800:;1801:;1802:;1803:;\
    1804:;1805:;1806:;1807:;1808:;1809:;1810:;1811:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;\
    1819:;1820:;1821:;1822:;1823:;1824:;1825:"
/-- The recorded number of reversed routes for row 048. -/
def RouteRow048Reversals : ℕ := 3444563247504

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 84) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow048Reversals j.val == 1)
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 84, RouteRow048Check j :=
  Scan000325.checkRow (w := 84) RouteRow048 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow048Reversals j == 1)
    (48, 48 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "1826:;1827:;1828:;1554:1;1829:;1830:;1628:\
    1;1699:1;1766:1;1831:;1832:;1833:;1834:;1835:;1836:;1837:;1838:;1839:;1068:0;1123:0;1370:0\
    \x3b1452:0;1194:0;1284:0;1374:10;1456:10;1198:10;1288:10;1520:0;1573:0;1715:0;1646:0;1780:\
    0;1840:;1841:;1842:;1577:10;1843:;1844:;1718:10;1649:10;1783:10;1845:;1846:;1847:;1848:;18\
    49:;1850:;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;18\
    64:;1865:;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;18\
    79:;1880:;1881:;1882:;1883:;1884:;1885:"
/-- The recorded number of reversed routes for row 049. -/
def RouteRow049Reversals : ℕ := 3925599846856

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 83) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow049Reversals j.val == 1)
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 83, RouteRow049Check j :=
  Scan000325.checkRow (w := 83) RouteRow049 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow049Reversals j == 1)
    (49, 49 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "1886:;1887:;1555:1;1830:1;1888:;1629:1;170\
    0:1;1767:1;1889:;1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897:;1067:0;1122:0;1369:0;1451\
    :0;1193:0;1283:0;1373:10;1455:10;1197:10;1287:10;1519:0;1572:0;1714:0;1645:0;1779:0;1898:;\
    1840:0;1899:;1576:10;1900:;1843:10;1717:10;1648:10;1782:10;1901:;1902:;1903:;1904:;1905:;1\
    906:;1907:;1908:;1909:;1910:;1911:;1912:;1913:;1914:;1915:;1916:;1917:;1918:;1919:;1920:;1\
    921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;1929:;1930:;1931:;1932:;1933:;1934:;1935:;1\
    936:;1937:;1938:;1939:;1940:;1941:"
/-- The recorded number of reversed routes for row 050. -/
def RouteRow050Reversals : ℕ := 2108828811500

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 82) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow050Reversals j.val == 1)
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 82, RouteRow050Check j :=
  Scan000325.checkRow (w := 82) RouteRow050 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow050Reversals j == 1)
    (50, 50 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "1942:;1559:1;1831:1;1889:1;1633:1;1703:1;1\
    769:1;1943:;1944:;1945:;1946:;1947:;1948:;1949:;1950:;1951:;1069:0;1124:0;1371:0;1453:0;11\
    95:0;1285:0;1378:10;1460:10;1202:10;1292:10;1521:0;1574:0;1716:0;1647:0;1781:0;1899:0;1842\
    :0;1952:;1581:10;1901:10;1845:10;1721:10;1653:10;1785:10;1953:;1954:;1955:;1956:;1957:;195\
    8:;1959:;1960:;1961:;1962:;1963:;1964:;1965:;1966:;1967:;1968:;1969:;1970:;1971:;1972:;197\
    3:;1974:;1975:;1976:;1977:;1978:;1979:;1980:;1981:;1982:;1983:;1984:;1985:;1986:;1987:;198\
    8:;1989:;1990:;1991:;1992:;1993:"
/-- The recorded number of reversed routes for row 051. -/
def RouteRow051Reversals : ℕ := 1090921627774

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 81) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow051Reversals j.val == 1)
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 81, RouteRow051Check j :=
  Scan000325.checkRow (w := 81) RouteRow051 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow051Reversals j == 1)
    (51, 51 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 2) := doubleRoutes% "1994:;1995:;1996:;1997:;1995:1;1996:1;1997:1;1\
    998:;1070:0;1125:0;1379:0;1461:0;1203:0;1293:0;1379:10;1461:10;1203:10;1293:10;1522:0;1582:0;1\
    722:0;1654:0;1786:0;1902:0;1846:0;1954:0;1582:10;1902:10;1846:10;1722:10;1654:10;1786:10;1954:\
    10;1999:;2000:;2001:;2002:;2000:1;2001:1;2002:1;2003:;2004:;2005:;2006:;2005:1;2006:1;2007:;20\
    08:;2009:;2010:;2011:;2012:;2013:;2014:;2015:;2016:;2009:1;2013:1;2014:1;2010:1;2011:1;2012:1;\
    2015:1;2016:1;2017:;2018:;2019:;2020:;2018:1;2019:1;2020:1;2021:;2022:"
/-- The recorded number of reversed routes for row 059. -/
def RouteRow059Reversals : ℕ := 8589934336

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 73) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow059Reversals j.val == 1)
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 73, RouteRow059Check j :=
  Scan000325.checkRow (w := 73) RouteRow059 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow059Reversals j == 1)
    (59, 59 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "2023:;2024:;2025:;2026:;2027:;2028:;2029:;\
    1072:0;1127:0;1381:0;1463:0;1205:0;1295:0;1384:10;1466:10;1208:10;1298:10;1524:0;1584:0;17\
    24:0;1656:0;1788:0;1904:0;1848:0;1956:0;1587:10;1907:10;1851:10;1727:10;1659:10;1791:10;19\
    59:10;2001:0;2030:;2031:;2032:;2033:;2034:;2035:;2036:;2037:;2038:;2039:;2040:;2041:;2042:\
    \x3b2043:;2044:;2045:;2046:;2047:;2048:;2049:;2050:;2051:;2052:;2053:;2054:;2055:;2056:;20\
    57:;2058:;2059:;2060:;2061:;2062:;2063:;2064:;2065:;2066:;2067:;2068:"
/-- The recorded number of reversed routes for row 060. -/
def RouteRow060Reversals : ℕ := 8589934464

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 72) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow060Reversals j.val == 1)
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 72, RouteRow060Check j :=
  Scan000325.checkRow (w := 72) RouteRow060 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow060Reversals j == 1)
    (60, 60 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "2069:;2070:;2027:1;2071:;2072:;2073:;1071:\
    0;1126:0;1380:0;1462:0;1204:0;1294:0;1383:10;1465:10;1207:10;1297:10;1523:0;1583:0;1723:0;\
    1655:0;1787:0;1903:0;1847:0;1955:0;1586:10;1906:10;1850:10;1726:10;1658:10;1790:10;1958:10\
    \x3b2000:0;2074:;2030:0;2075:;2076:;2033:10;2077:;2078:;2079:;2080:;2081:;2082:;2083:;2084\
    :;2085:;2086:;2087:;2088:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;2099\
    :;2100:;2101:;2102:;2103:;2104:;2105:;2106:;2107:;2108:;2109:;2110:"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ := 81604378564

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 71) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 71, RouteRow061Check j :=
  Scan000325.checkRow (w := 71) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 61 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "2111:;2028:1;2072:1;2112:;2113:;1073:0;112\
    8:0;1382:0;1464:0;1206:0;1296:0;1385:10;1467:10;1209:10;1299:10;1525:0;1585:0;1725:0;1657:\
    0;1789:0;1905:0;1849:0;1957:0;1588:10;1908:10;1852:10;1728:10;1660:10;1792:10;1960:10;2002\
    :0;2075:0;2032:0;2114:;2077:10;2035:10;2115:;2116:;2117:;2118:;2119:;2120:;2121:;2122:;212\
    3:;2124:;2125:;2126:;2127:;2128:;2129:;2130:;2131:;2132:;2133:;2134:;2135:;2136:;2137:;213\
    8:;2139:;2140:;2141:;2142:;2143:;2144:;2145:;2146:;2147:;2148:"
/-- The recorded number of reversed routes for row 062. -/
def RouteRow062Reversals : ℕ := 60129542118

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 70) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow062Reversals j.val == 1)
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 70, RouteRow062Check j :=
  Scan000325.checkRow (w := 70) RouteRow062 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow062Reversals j == 1)
    (62, 62 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "2149:;1074:0;1129:0;1386:0;1468:0;1210:0;1300:\
    0;1386:10;1468:10;1210:10;1300:10;1526:0;1589:0;1729:0;1661:0;1793:0;1909:0;1853:0;1961:0;1589\
    :10;1909:10;1853:10;1729:10;1661:10;1793:10;1961:10;2003:0;2078:0;2036:0;2116:0;2078:10;2036:1\
    0;2116:10;2150:;2151:;2152:;2153:;2152:1;2153:1;2154:;2155:;2156:;2157:;2158:;2159:;2160:;2161\
    :;2162:;2163:;2156:1;2160:1;2161:1;2157:1;2158:1;2159:1;2162:1;2163:1;2164:;2165:;2166:;2167:;\
    2165:1;2166:1;2167:1;2168:;2169:"
/-- The recorded number of reversed routes for row 066. -/
def RouteRow066Reversals : ℕ := 8589934590

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 66) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 66, RouteRow066Check j :=
  Scan000325.checkRow (w := 66) RouteRow066 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow066Reversals j == 1)
    (66, 66 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 100. -/
def RouteRow100 : Array (Route 2) := doubleRoutes% "2170:;2171:;2171:0;2171:1;2171:10;2172:;21\
    72:0;2173:;2174:;2174:0;2175:;2176:;2176:0;2177:;2177:0;2173:1;2176:1;2176:10;2174:1;2174:\
    10;2175:1;2177:1;2177:10;2178:;2179:;2179:0;2180:;2179:1;2179:10;2180:1;2181:;2181:0"
/-- The recorded number of reversed routes for row 100. -/
def RouteRow100Reversals : ℕ := 0

/-- The route validity condition for a column of row 100. -/
abbrev RouteRow100Check (j : Fin 32) : Prop :=
  let route := (RouteRow100[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow100Reversals j.val == 1)
    (100, 100 + j.val) = true

theorem RouteRow100OK : ∀ j : Fin 32, RouteRow100Check j :=
  Scan000325.checkRow (w := 32) RouteRow100 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow100Reversals j == 1)
    (100, 100 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 101. -/
def RouteRow101 : Array (Route 2) := doubleRoutes% "2182:;2183:;2184:;2185:;2186:;2187:;2188:;2189\
    :;2190:;2191:;2192:;2193:;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;2202:;2203:;2204:;22\
    05:;2206:;2207:;2208:;2209:;2210:;2211:;2212:"
/-- The recorded number of reversed routes for row 101. -/
def RouteRow101Reversals : ℕ := 0

/-- The route validity condition for a column of row 101. -/
abbrev RouteRow101Check (j : Fin 31) : Prop :=
  let route := (RouteRow101[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow101Reversals j.val == 1)
    (101, 101 + j.val) = true

theorem RouteRow101OK : ∀ j : Fin 31, RouteRow101Check j :=
  Scan000325.checkRow (w := 31) RouteRow101 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow101Reversals j == 1)
    (101, 101 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 105. -/
def RouteRow105 : Array (Route 2) := doubleRoutes% "2213:;2214:;2215:;2216:;2217:;2218:;2219:;2220\
    :;2221:;2222:;2215:1;2219:1;2220:1;2216:1;2217:1;2218:1;2221:1;2222:1;2223:;2224:;2225:;2226:;\
    2224:1;2225:1;2226:1;2227:;2228:"
/-- The recorded number of reversed routes for row 105. -/
def RouteRow105Reversals : ℕ := 0

/-- The route validity condition for a column of row 105. -/
abbrev RouteRow105Check (j : Fin 27) : Prop :=
  let route := (RouteRow105[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow105Reversals j.val == 1)
    (105, 105 + j.val) = true

theorem RouteRow105OK : ∀ j : Fin 27, RouteRow105Check j :=
  Scan000325.checkRow (w := 27) RouteRow105 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow105Reversals j == 1)
    (105, 105 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 107. -/
def RouteRow107 : Array (Route 2) := doubleRoutes% "2229:;2230:;2230:0;2231:;2232:;2232:0;2233:;22\
    33:0;2234:;2235:;2235:0;2236:;2236:0;2237:;2238:;2238:0;2239:;2240:;2240:0;2241:;2242:;2242:0;\
    2243:;2244:;2244:0"
/-- The recorded number of reversed routes for row 107. -/
def RouteRow107Reversals : ℕ := 0

/-- The route validity condition for a column of row 107. -/
abbrev RouteRow107Check (j : Fin 25) : Prop :=
  let route := (RouteRow107[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow107Reversals j.val == 1)
    (107, 107 + j.val) = true

theorem RouteRow107OK : ∀ j : Fin 25, RouteRow107Check j :=
  Scan000325.checkRow (w := 25) RouteRow107 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow107Reversals j == 1)
    (107, 107 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 108. -/
def RouteRow108 : Array (Route 2) := doubleRoutes% "2245:;2246:;2247:;2248:;2249:;2250:;2251:;2236\
    :1;2252:;2253:;2254:;2255:;2256:;2257:;2258:;2259:;2260:;2261:;2262:;2263:;2264:;2265:;2266:;2\
    267:"
/-- The recorded number of reversed routes for row 108. -/
def RouteRow108Reversals : ℕ := 128

/-- The route validity condition for a column of row 108. -/
abbrev RouteRow108Check (j : Fin 24) : Prop :=
  let route := (RouteRow108[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow108Reversals j.val == 1)
    (108, 108 + j.val) = true

theorem RouteRow108OK : ∀ j : Fin 24, RouteRow108Check j :=
  Scan000325.checkRow (w := 24) RouteRow108 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow108Reversals j == 1)
    (108, 108 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 110. -/
def RouteRow110 : Array (Route 2) := doubleRoutes% "2268:;2269:;2269:0;2270:;2270:0;2237:1;2271:;2\
    271:0;2256:1;2256:10;2272:;2273:;2273:0;2274:;2275:;2275:0;2276:;2277:;2277:0;2278:;2279:;2279\
    :0"
/-- The recorded number of reversed routes for row 110. -/
def RouteRow110Reversals : ℕ := 800

/-- The route validity condition for a column of row 110. -/
abbrev RouteRow110Check (j : Fin 22) : Prop :=
  let route := (RouteRow110[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow110Reversals j.val == 1)
    (110, 110 + j.val) = true

theorem RouteRow110OK : ∀ j : Fin 22, RouteRow110Check j :=
  Scan000325.checkRow (w := 22) RouteRow110 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow110Reversals j == 1)
    (110, 110 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 111. -/
def RouteRow111 : Array (Route 2) := doubleRoutes% "2280:;2281:;2282:;2283:;2235:1;2284:;2285:;225\
    2:1;2253:10;2271:1;2286:;2287:;2288:;2289:;2290:;2291:;2292:;2293:;2294:;2295:;2296:"
/-- The recorded number of reversed routes for row 111. -/
def RouteRow111Reversals : ℕ := 912

/-- The route validity condition for a column of row 111. -/
abbrev RouteRow111Check (j : Fin 21) : Prop :=
  let route := (RouteRow111[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow111Reversals j.val == 1)
    (111, 111 + j.val) = true

theorem RouteRow111OK : ∀ j : Fin 21, RouteRow111Check j :=
  Scan000325.checkRow (w := 21) RouteRow111 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow111Reversals j == 1)
    (111, 111 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 113. -/
def RouteRow113 : Array (Route 2) := doubleRoutes% "2297:;2298:;2238:1;2286:1;2287:10;2257:1;2258:\
    10;2273:1;2299:;2300:;2301:;2302:;2303:;2304:;2305:;2306:;2307:;2308:;2309:"
/-- The recorded number of reversed routes for row 113. -/
def RouteRow113Reversals : ℕ := 252

/-- The route validity condition for a column of row 113. -/
abbrev RouteRow113Check (j : Fin 19) : Prop :=
  let route := (RouteRow113[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow113Reversals j.val == 1)
    (113, 113 + j.val) = true

theorem RouteRow113OK : ∀ j : Fin 19, RouteRow113Check j :=
  Scan000325.checkRow (w := 19) RouteRow113 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow113Reversals j == 1)
    (113, 113 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 123. -/
def RouteRow123 : Array (Route 2) := doubleRoutes% "2310:;2311:;2311:0;2312:;2311:1;2311:10;23\
    12:1;2313:;2313:0"
/-- The recorded number of reversed routes for row 123. -/
def RouteRow123Reversals : ℕ := 0

/-- The route validity condition for a column of row 123. -/
abbrev RouteRow123Check (j : Fin 9) : Prop :=
  let route := (RouteRow123[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow123Reversals j.val == 1)
    (123, 123 + j.val) = true

theorem RouteRow123OK : ∀ j : Fin 9, RouteRow123Check j :=
  Scan000325.checkRow (w := 9) RouteRow123 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow123Reversals j == 1)
    (123, 123 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

/-- The flag-action routes for row index 124. -/
def RouteRow124 : Array (Route 2) := doubleRoutes% "2314:;2315:;2316:;2317:;2318:;2319:;2320:;2321\
    :"
/-- The recorded number of reversed routes for row 124. -/
def RouteRow124Reversals : ℕ := 0

/-- The route validity condition for a column of row 124. -/
abbrev RouteRow124Check (j : Fin 8) : Prop :=
  let route := (RouteRow124[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow124Reversals j.val == 1)
    (124, 124 + j.val) = true

theorem RouteRow124OK : ∀ j : Fin 8, RouteRow124Check j :=
  Scan000325.checkRow (w := 8) RouteRow124 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow124Reversals j == 1)
    (124, 124 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 126. -/
def RouteRow126 : Array (Route 2) := doubleRoutes% "2322:;2319:1;2319:10;2323:;2324:;2324:0"
/-- The recorded number of reversed routes for row 126. -/
def RouteRow126Reversals : ℕ := 6

/-- The route validity condition for a column of row 126. -/
abbrev RouteRow126Check (j : Fin 6) : Prop :=
  let route := (RouteRow126[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow126Reversals j.val == 1)
    (126, 126 + j.val) = true

theorem RouteRow126OK : ∀ j : Fin 6, RouteRow126Check j :=
  Scan000325.checkRow (w := 6) RouteRow126 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow126Reversals j == 1)
    (126, 126 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 130. -/
def RouteRow130 : Array (Route 2) := doubleRoutes% "2325:;2326:"
/-- The recorded number of reversed routes for row 130. -/
def RouteRow130Reversals : ℕ := 0

/-- The route validity condition for a column of row 130. -/
abbrev RouteRow130Check (j : Fin 2) : Prop :=
  let route := (RouteRow130[j.val]?).getD default
  numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow130Reversals j.val == 1)
    (130, 130 + j.val) = true

theorem RouteRow130OK : ∀ j : Fin 2, RouteRow130Check j :=
  Scan000325.checkRow (w := 2) RouteRow130 (fun j route =>
    numericPackedEitherRouteOK 132 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow130Reversals j == 1)
    (130, 130 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block110
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block110 -/
section
/- EN.Certificate.ReplayFlagActions.Block110.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block110



open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 132) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 132) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 132 := @Nat.sub_lt_sub_right j.val 132 0 h j.isLt
  let k : Fin 132 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val - 0]?.getD default)
    (packedImage 1 RouteRow000Reversals (j.val - 0) == 1)
    (blockIndex 0, j) (by
      simpa only [flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow001Valid (j : Fin 132) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 1, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 131 := @Nat.sub_lt_sub_right j.val 132 1 h j.isLt
  let k : Fin 131 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow001[j.val - 1]?.getD default)
    (packedImage 1 RouteRow001Reversals (j.val - 1) == 1)
    (blockIndex 1, j) (by
      simpa only [flagsSize, blockIndex_value 1 (by decide)] using hk)
theorem RouteRow005Valid (j : Fin 132) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 5, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 127 := @Nat.sub_lt_sub_right j.val 132 5 h j.isLt
  let k : Fin 127 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow005[j.val - 5]?.getD default)
    (packedImage 1 RouteRow005Reversals (j.val - 5) == 1)
    (blockIndex 5, j) (by
      simpa only [flagsSize, blockIndex_value 5 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 132) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 126 := @Nat.sub_lt_sub_right j.val 132 6 h j.isLt
  let k : Fin 126 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val - 6]?.getD default)
    (packedImage 1 RouteRow006Reversals (j.val - 6) == 1)
    (blockIndex 6, j) (by
      simpa only [flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 132) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 125 := @Nat.sub_lt_sub_right j.val 132 7 h j.isLt
  let k : Fin 125 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val - 7]?.getD default)
    (packedImage 1 RouteRow007Reversals (j.val - 7) == 1)
    (blockIndex 7, j) (by
      simpa only [flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow008Valid (j : Fin 132) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 124 := @Nat.sub_lt_sub_right j.val 132 8 h j.isLt
  let k : Fin 124 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow008[j.val - 8]?.getD default)
    (packedImage 1 RouteRow008Reversals (j.val - 8) == 1)
    (blockIndex 8, j) (by
      simpa only [flagsSize, blockIndex_value 8 (by decide)] using hk)
theorem RouteRow011Valid (j : Fin 132) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 121 := @Nat.sub_lt_sub_right j.val 132 11 h j.isLt
  let k : Fin 121 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow011[j.val - 11]?.getD default)
    (packedImage 1 RouteRow011Reversals (j.val - 11) == 1)
    (blockIndex 11, j) (by
      simpa only [flagsSize, blockIndex_value 11 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 132) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 120 := @Nat.sub_lt_sub_right j.val 132 12 h j.isLt
  let k : Fin 120 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val - 12]?.getD default)
    (packedImage 1 RouteRow012Reversals (j.val - 12) == 1)
    (blockIndex 12, j) (by
      simpa only [flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 132) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 119 := @Nat.sub_lt_sub_right j.val 132 13 h j.isLt
  let k : Fin 119 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val - 13]?.getD default)
    (packedImage 1 RouteRow013Reversals (j.val - 13) == 1)
    (blockIndex 13, j) (by
      simpa only [flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow027Valid (j : Fin 132) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 27, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 105 := @Nat.sub_lt_sub_right j.val 132 27 h j.isLt
  let k : Fin 105 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow027[j.val - 27]?.getD default)
    (packedImage 1 RouteRow027Reversals (j.val - 27) == 1)
    (blockIndex 27, j) (by
      simpa only [flagsSize, blockIndex_value 27 (by decide)] using hk)
theorem RouteRow028Valid (j : Fin 132) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 28, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 104 := @Nat.sub_lt_sub_right j.val 132 28 h j.isLt
  let k : Fin 104 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow028[j.val - 28]?.getD default)
    (packedImage 1 RouteRow028Reversals (j.val - 28) == 1)
    (blockIndex 28, j) (by
      simpa only [flagsSize, blockIndex_value 28 (by decide)] using hk)
theorem RouteRow030Valid (j : Fin 132) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 30, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 102 := @Nat.sub_lt_sub_right j.val 132 30 h j.isLt
  let k : Fin 102 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow030[j.val - 30]?.getD default)
    (packedImage 1 RouteRow030Reversals (j.val - 30) == 1)
    (blockIndex 30, j) (by
      simpa only [flagsSize, blockIndex_value 30 (by decide)] using hk)
theorem RouteRow034Valid (j : Fin 132) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 34, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 98 := @Nat.sub_lt_sub_right j.val 132 34 h j.isLt
  let k : Fin 98 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow034[j.val - 34]?.getD default)
    (packedImage 1 RouteRow034Reversals (j.val - 34) == 1)
    (blockIndex 34, j) (by
      simpa only [flagsSize, blockIndex_value 34 (by decide)] using hk)
theorem RouteRow035Valid (j : Fin 132) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 97 := @Nat.sub_lt_sub_right j.val 132 35 h j.isLt
  let k : Fin 97 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val - 35]?.getD default)
    (packedImage 1 RouteRow035Reversals (j.val - 35) == 1)
    (blockIndex 35, j) (by
      simpa only [flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow036Valid (j : Fin 132) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 36, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 96 := @Nat.sub_lt_sub_right j.val 132 36 h j.isLt
  let k : Fin 96 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow036[j.val - 36]?.getD default)
    (packedImage 1 RouteRow036Reversals (j.val - 36) == 1)
    (blockIndex 36, j) (by
      simpa only [flagsSize, blockIndex_value 36 (by decide)] using hk)
theorem RouteRow037Valid (j : Fin 132) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 95 := @Nat.sub_lt_sub_right j.val 132 37 h j.isLt
  let k : Fin 95 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow037[j.val - 37]?.getD default)
    (packedImage 1 RouteRow037Reversals (j.val - 37) == 1)
    (blockIndex 37, j) (by
      simpa only [flagsSize, blockIndex_value 37 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 132) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 94 := @Nat.sub_lt_sub_right j.val 132 38 h j.isLt
  let k : Fin 94 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val - 38]?.getD default)
    (packedImage 1 RouteRow038Reversals (j.val - 38) == 1)
    (blockIndex 38, j) (by
      simpa only [flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow039Valid (j : Fin 132) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 93 := @Nat.sub_lt_sub_right j.val 132 39 h j.isLt
  let k : Fin 93 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow039[j.val - 39]?.getD default)
    (packedImage 1 RouteRow039Reversals (j.val - 39) == 1)
    (blockIndex 39, j) (by
      simpa only [flagsSize, blockIndex_value 39 (by decide)] using hk)
theorem RouteRow044Valid (j : Fin 132) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 44, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 88 := @Nat.sub_lt_sub_right j.val 132 44 h j.isLt
  let k : Fin 88 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow044[j.val - 44]?.getD default)
    (packedImage 1 RouteRow044Reversals (j.val - 44) == 1)
    (blockIndex 44, j) (by
      simpa only [flagsSize, blockIndex_value 44 (by decide)] using hk)
theorem RouteRow045Valid (j : Fin 132) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 87 := @Nat.sub_lt_sub_right j.val 132 45 h j.isLt
  let k : Fin 87 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow045[j.val - 45]?.getD default)
    (packedImage 1 RouteRow045Reversals (j.val - 45) == 1)
    (blockIndex 45, j) (by
      simpa only [flagsSize, blockIndex_value 45 (by decide)] using hk)
theorem RouteRow046Valid (j : Fin 132) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 86 := @Nat.sub_lt_sub_right j.val 132 46 h j.isLt
  let k : Fin 86 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow046[j.val - 46]?.getD default)
    (packedImage 1 RouteRow046Reversals (j.val - 46) == 1)
    (blockIndex 46, j) (by
      simpa only [flagsSize, blockIndex_value 46 (by decide)] using hk)
theorem RouteRow047Valid (j : Fin 132) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 85 := @Nat.sub_lt_sub_right j.val 132 47 h j.isLt
  let k : Fin 85 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow047[j.val - 47]?.getD default)
    (packedImage 1 RouteRow047Reversals (j.val - 47) == 1)
    (blockIndex 47, j) (by
      simpa only [flagsSize, blockIndex_value 47 (by decide)] using hk)
theorem RouteRow048Valid (j : Fin 132) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 48, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 84 := @Nat.sub_lt_sub_right j.val 132 48 h j.isLt
  let k : Fin 84 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow048[j.val - 48]?.getD default)
    (packedImage 1 RouteRow048Reversals (j.val - 48) == 1)
    (blockIndex 48, j) (by
      simpa only [flagsSize, blockIndex_value 48 (by decide)] using hk)
theorem RouteRow049Valid (j : Fin 132) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 83 := @Nat.sub_lt_sub_right j.val 132 49 h j.isLt
  let k : Fin 83 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow049[j.val - 49]?.getD default)
    (packedImage 1 RouteRow049Reversals (j.val - 49) == 1)
    (blockIndex 49, j) (by
      simpa only [flagsSize, blockIndex_value 49 (by decide)] using hk)
theorem RouteRow050Valid (j : Fin 132) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 50, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 82 := @Nat.sub_lt_sub_right j.val 132 50 h j.isLt
  let k : Fin 82 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow050[j.val - 50]?.getD default)
    (packedImage 1 RouteRow050Reversals (j.val - 50) == 1)
    (blockIndex 50, j) (by
      simpa only [flagsSize, blockIndex_value 50 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 132) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 81 := @Nat.sub_lt_sub_right j.val 132 51 h j.isLt
  let k : Fin 81 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow051[j.val - 51]?.getD default)
    (packedImage 1 RouteRow051Reversals (j.val - 51) == 1)
    (blockIndex 51, j) (by
      simpa only [flagsSize, blockIndex_value 51 (by decide)] using hk)
theorem RouteRow059Valid (j : Fin 132) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 73 := @Nat.sub_lt_sub_right j.val 132 59 h j.isLt
  let k : Fin 73 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow059[j.val - 59]?.getD default)
    (packedImage 1 RouteRow059Reversals (j.val - 59) == 1)
    (blockIndex 59, j) (by
      simpa only [flagsSize, blockIndex_value 59 (by decide)] using hk)
theorem RouteRow060Valid (j : Fin 132) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 72 := @Nat.sub_lt_sub_right j.val 132 60 h j.isLt
  let k : Fin 72 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow060[j.val - 60]?.getD default)
    (packedImage 1 RouteRow060Reversals (j.val - 60) == 1)
    (blockIndex 60, j) (by
      simpa only [flagsSize, blockIndex_value 60 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 132) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 71 := @Nat.sub_lt_sub_right j.val 132 61 h j.isLt
  let k : Fin 71 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val - 61]?.getD default)
    (packedImage 1 RouteRow061Reversals (j.val - 61) == 1)
    (blockIndex 61, j) (by
      simpa only [flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow062Valid (j : Fin 132) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 70 := @Nat.sub_lt_sub_right j.val 132 62 h j.isLt
  let k : Fin 70 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow062[j.val - 62]?.getD default)
    (packedImage 1 RouteRow062Reversals (j.val - 62) == 1)
    (blockIndex 62, j) (by
      simpa only [flagsSize, blockIndex_value 62 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 132) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 66 := @Nat.sub_lt_sub_right j.val 132 66 h j.isLt
  let k : Fin 66 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val - 66]?.getD default)
    (packedImage 1 RouteRow066Reversals (j.val - 66) == 1)
    (blockIndex 66, j) (by
      simpa only [flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow100Valid (j : Fin 132) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 100, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 32 := @Nat.sub_lt_sub_right j.val 132 100 h j.isLt
  let k : Fin 32 := ⟨j.val - 100, hj⟩
  have he : 100 + (j.val - 100) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow100OK k
  unfold RouteRow100Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow100[j.val - 100]?.getD default)
    (packedImage 1 RouteRow100Reversals (j.val - 100) == 1)
    (blockIndex 100, j) (by
      simpa only [flagsSize, blockIndex_value 100 (by decide)] using hk)
theorem RouteRow101Valid (j : Fin 132) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 101, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 31 := @Nat.sub_lt_sub_right j.val 132 101 h j.isLt
  let k : Fin 31 := ⟨j.val - 101, hj⟩
  have he : 101 + (j.val - 101) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow101OK k
  unfold RouteRow101Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow101[j.val - 101]?.getD default)
    (packedImage 1 RouteRow101Reversals (j.val - 101) == 1)
    (blockIndex 101, j) (by
      simpa only [flagsSize, blockIndex_value 101 (by decide)] using hk)
theorem RouteRow105Valid (j : Fin 132) (h : 105 ≤ j.val) :
    let route := (RouteRow105[j.val - 105]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 105, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 105 < 27 := @Nat.sub_lt_sub_right j.val 132 105 h j.isLt
  let k : Fin 27 := ⟨j.val - 105, hj⟩
  have he : 105 + (j.val - 105) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow105OK k
  unfold RouteRow105Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow105[j.val - 105]?.getD default)
    (packedImage 1 RouteRow105Reversals (j.val - 105) == 1)
    (blockIndex 105, j) (by
      simpa only [flagsSize, blockIndex_value 105 (by decide)] using hk)
theorem RouteRow107Valid (j : Fin 132) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 107, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 25 := @Nat.sub_lt_sub_right j.val 132 107 h j.isLt
  let k : Fin 25 := ⟨j.val - 107, hj⟩
  have he : 107 + (j.val - 107) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow107OK k
  unfold RouteRow107Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow107[j.val - 107]?.getD default)
    (packedImage 1 RouteRow107Reversals (j.val - 107) == 1)
    (blockIndex 107, j) (by
      simpa only [flagsSize, blockIndex_value 107 (by decide)] using hk)
theorem RouteRow108Valid (j : Fin 132) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 108, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 24 := @Nat.sub_lt_sub_right j.val 132 108 h j.isLt
  let k : Fin 24 := ⟨j.val - 108, hj⟩
  have he : 108 + (j.val - 108) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow108OK k
  unfold RouteRow108Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow108[j.val - 108]?.getD default)
    (packedImage 1 RouteRow108Reversals (j.val - 108) == 1)
    (blockIndex 108, j) (by
      simpa only [flagsSize, blockIndex_value 108 (by decide)] using hk)
theorem RouteRow110Valid (j : Fin 132) (h : 110 ≤ j.val) :
    let route := (RouteRow110[j.val - 110]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 110, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 110 < 22 := @Nat.sub_lt_sub_right j.val 132 110 h j.isLt
  let k : Fin 22 := ⟨j.val - 110, hj⟩
  have he : 110 + (j.val - 110) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow110OK k
  unfold RouteRow110Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow110[j.val - 110]?.getD default)
    (packedImage 1 RouteRow110Reversals (j.val - 110) == 1)
    (blockIndex 110, j) (by
      simpa only [flagsSize, blockIndex_value 110 (by decide)] using hk)
theorem RouteRow111Valid (j : Fin 132) (h : 111 ≤ j.val) :
    let route := (RouteRow111[j.val - 111]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 111, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 111 < 21 := @Nat.sub_lt_sub_right j.val 132 111 h j.isLt
  let k : Fin 21 := ⟨j.val - 111, hj⟩
  have he : 111 + (j.val - 111) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow111OK k
  unfold RouteRow111Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow111[j.val - 111]?.getD default)
    (packedImage 1 RouteRow111Reversals (j.val - 111) == 1)
    (blockIndex 111, j) (by
      simpa only [flagsSize, blockIndex_value 111 (by decide)] using hk)
theorem RouteRow113Valid (j : Fin 132) (h : 113 ≤ j.val) :
    let route := (RouteRow113[j.val - 113]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 113, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 113 < 19 := @Nat.sub_lt_sub_right j.val 132 113 h j.isLt
  let k : Fin 19 := ⟨j.val - 113, hj⟩
  have he : 113 + (j.val - 113) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow113OK k
  unfold RouteRow113Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow113[j.val - 113]?.getD default)
    (packedImage 1 RouteRow113Reversals (j.val - 113) == 1)
    (blockIndex 113, j) (by
      simpa only [flagsSize, blockIndex_value 113 (by decide)] using hk)
theorem RouteRow123Valid (j : Fin 132) (h : 123 ≤ j.val) :
    let route := (RouteRow123[j.val - 123]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 123, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 123 < 9 := @Nat.sub_lt_sub_right j.val 132 123 h j.isLt
  let k : Fin 9 := ⟨j.val - 123, hj⟩
  have he : 123 + (j.val - 123) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow123OK k
  unfold RouteRow123Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow123[j.val - 123]?.getD default)
    (packedImage 1 RouteRow123Reversals (j.val - 123) == 1)
    (blockIndex 123, j) (by
      simpa only [flagsSize, blockIndex_value 123 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 132) (h : 124 ≤ j.val) :
    let route := (RouteRow124[j.val - 124]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 124, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 124 < 8 := @Nat.sub_lt_sub_right j.val 132 124 h j.isLt
  let k : Fin 8 := ⟨j.val - 124, hj⟩
  have he : 124 + (j.val - 124) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow124OK k
  unfold RouteRow124Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow124[j.val - 124]?.getD default)
    (packedImage 1 RouteRow124Reversals (j.val - 124) == 1)
    (blockIndex 124, j) (by
      simpa only [flagsSize, blockIndex_value 124 (by decide)] using hk)
theorem RouteRow126Valid (j : Fin 132) (h : 126 ≤ j.val) :
    let route := (RouteRow126[j.val - 126]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 126, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 126 < 6 := @Nat.sub_lt_sub_right j.val 132 126 h j.isLt
  let k : Fin 6 := ⟨j.val - 126, hj⟩
  have he : 126 + (j.val - 126) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow126OK k
  unfold RouteRow126Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow126[j.val - 126]?.getD default)
    (packedImage 1 RouteRow126Reversals (j.val - 126) == 1)
    (blockIndex 126, j) (by
      simpa only [flagsSize, blockIndex_value 126 (by decide)] using hk)
theorem RouteRow130Valid (j : Fin 132) (h : 130 ≤ j.val) :
    let route := (RouteRow130[j.val - 130]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 130, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 130 < 2 := @Nat.sub_lt_sub_right j.val 132 130 h j.isLt
  let k : Fin 2 := ⟨j.val - 130, hj⟩
  have he : 130 + (j.val - 130) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow130OK k
  unfold RouteRow130Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow130[j.val - 130]?.getD default)
    (packedImage 1 RouteRow130Reversals (j.val - 130) == 1)
    (blockIndex 130, j) (by
      simpa only [flagsSize, blockIndex_value 130 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 132) : Fin 43 × List (Fin 2) :=
  (if i.val < 66 then (if i.val < 33 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4
    then (if i.val < 2 then (if i.val < 1 then (0, []) else (1, [])) else (if i.val < 3 then (1,
    [0]) else (1, [1]))) else (if i.val < 6 then (if i.val < 5 then (1, [1, 0]) else (2, []))
    else (if i.val < 7 then (3, []) else (4, [])))) else (if i.val < 12 then (if i.val < 10 then
    (if i.val < 9 then (5, []) else (4, [0])) else (if i.val < 11 then (5, [0]) else (6, [])))
    else (if i.val < 14 then (if i.val < 13 then (7, []) else (8, [])) else (if i.val < 15 then
    (7, [0]) else (8, [0]))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then
    (if i.val < 17 then (2, [1]) else (3, [1])) else (if i.val < 19 then (7, [1]) else (8, [1
    ]))) else (if i.val < 22 then (if i.val < 21 then (7, [1, 0]) else (8, [1, 0])) else (if
    i.val < 23 then (4, [1]) else (5, [1])))) else (if i.val < 28 then (if i.val < 26 then (if
    i.val < 25 then (4, [1, 0]) else (5, [1, 0])) else (if i.val < 27 then (6, [1]) else (9, [
    ]))) else (if i.val < 30 then (if i.val < 29 then (10, []) else (10, [0])) else (if i.val <
    31 then (11, []) else (if i.val < 32 then (10, [1]) else (10, [1, 0]))))))) else (if i.val <
    49 then (if i.val < 41 then (if i.val < 37 then (if i.val < 35 then (if i.val < 34 then (11,
    [1]) else (12, [])) else (if i.val < 36 then (13, []) else (14, []))) else (if i.val < 39
    then (if i.val < 38 then (15, []) else (16, [])) else (if i.val < 40 then (17, []) else (14,
    [1])))) else (if i.val < 45 then (if i.val < 43 then (if i.val < 42 then (15, [1]) else (16,
    [1])) else (if i.val < 44 then (17, [1]) else (18, []))) else (if i.val < 47 then (if i.val
    < 46 then (19, []) else (20, [])) else (if i.val < 48 then (21, []) else (22, []))))) else
    (if i.val < 57 then (if i.val < 53 then (if i.val < 51 then (if i.val < 50 then (23, [])
    else (24, [])) else (if i.val < 52 then (25, []) else (19, [1]))) else (if i.val < 55 then
    (if i.val < 54 then (23, [1]) else (24, [1])) else (if i.val < 56 then (20, [1]) else (21, [
    1])))) else (if i.val < 61 then (if i.val < 59 then (if i.val < 58 then (22, [1]) else (25,
    [1])) else (if i.val < 60 then (26, []) else (27, []))) else (if i.val < 63 then (if i.val <
    62 then (28, []) else (29, [])) else (if i.val < 64 then (27, [1]) else (if i.val < 65 then
    (28, [1]) else (29, [1])))))))) else (if i.val < 99 then (if i.val < 82 then (if i.val < 74
    then (if i.val < 70 then (if i.val < 68 then (if i.val < 67 then (30, []) else (12, [0]))
    else (if i.val < 69 then (13, [0]) else (16, [0]))) else (if i.val < 72 then (if i.val < 71
    then (17, [0]) else (14, [0])) else (if i.val < 73 then (15, [0]) else (16, [1, 0])))) else
    (if i.val < 78 then (if i.val < 76 then (if i.val < 75 then (17, [1, 0]) else (14, [1, 0]))
    else (if i.val < 77 then (15, [1, 0]) else (18, [0]))) else (if i.val < 80 then (if i.val <
    79 then (19, [0]) else (21, [0])) else (if i.val < 81 then (20, [0]) else (22, [0]))))) else
    (if i.val < 90 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then (24, [0])
    else (23, [0])) else (if i.val < 85 then (25, [0]) else (19, [1, 0]))) else (if i.val < 88
    then (if i.val < 87 then (24, [1, 0]) else (23, [1, 0])) else (if i.val < 89 then (21, [1, 0
    ]) else (20, [1, 0])))) else (if i.val < 94 then (if i.val < 92 then (if i.val < 91 then
    (22, [1, 0]) else (25, [1, 0])) else (if i.val < 93 then (26, [0]) else (28, [0]))) else (if
    i.val < 96 then (if i.val < 95 then (27, [0]) else (29, [0])) else (if i.val < 97 then (28,
    [1, 0]) else (if i.val < 98 then (27, [1, 0]) else (29, [1, 0]))))))) else (if i.val < 115
    then (if i.val < 107 then (if i.val < 103 then (if i.val < 101 then (if i.val < 100 then
    (30, [0]) else (31, [])) else (if i.val < 102 then (32, []) else (32, [0]))) else (if i.val
    < 105 then (if i.val < 104 then (32, [1]) else (32, [1, 0])) else (if i.val < 106 then (33,
    []) else (33, [0])))) else (if i.val < 111 then (if i.val < 109 then (if i.val < 108 then
    (34, []) else (35, [])) else (if i.val < 110 then (35, [0]) else (36, []))) else (if i.val <
    113 then (if i.val < 112 then (37, []) else (37, [0])) else (if i.val < 114 then (38, [])
    else (38, [0]))))) else (if i.val < 123 then (if i.val < 119 then (if i.val < 117 then (if
    i.val < 116 then (34, [1]) else (37, [1])) else (if i.val < 118 then (37, [1, 0]) else (35,
    [1]))) else (if i.val < 121 then (if i.val < 120 then (35, [1, 0]) else (36, [1])) else (if
    i.val < 122 then (38, [1]) else (38, [1, 0])))) else (if i.val < 127 then (if i.val < 125
    then (if i.val < 124 then (39, []) else (40, [])) else (if i.val < 126 then (40, [0]) else
    (41, []))) else (if i.val < 129 then (if i.val < 128 then (40, [1]) else (40, [1, 0])) else
    (if i.val < 130 then (41, [1]) else (if i.val < 131 then (42, []) else (42, [0])))))))))

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 43) : Fin 132 :=
  (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then blockIndex 0 else blockIndex 1) else (if i.val < 3 then blockIndex 5 else (if i.val < 4
    then blockIndex 6 else blockIndex 7))) else (if i.val < 7 then (if i.val < 6 then blockIndex
    8 else blockIndex 11) else (if i.val < 8 then blockIndex 12 else (if i.val < 9 then
    blockIndex 13 else blockIndex 27)))) else (if i.val < 15 then (if i.val < 12 then (if i.val
    < 11 then blockIndex 28 else blockIndex 30) else (if i.val < 13 then blockIndex 34 else (if
    i.val < 14 then blockIndex 35 else blockIndex 36))) else (if i.val < 18 then (if i.val < 16
    then blockIndex 37 else (if i.val < 17 then blockIndex 38 else blockIndex 39)) else (if
    i.val < 19 then blockIndex 44 else (if i.val < 20 then blockIndex 45 else blockIndex 46)))))
    else (if i.val < 32 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then
    blockIndex 47 else blockIndex 48) else (if i.val < 24 then blockIndex 49 else (if i.val < 25
    then blockIndex 50 else blockIndex 51))) else (if i.val < 29 then (if i.val < 27 then
    blockIndex 59 else (if i.val < 28 then blockIndex 60 else blockIndex 61)) else (if i.val <
    30 then blockIndex 62 else (if i.val < 31 then blockIndex 66 else blockIndex 100)))) else
    (if i.val < 37 then (if i.val < 34 then (if i.val < 33 then blockIndex 101 else blockIndex
    105) else (if i.val < 35 then blockIndex 107 else (if i.val < 36 then blockIndex 108 else
    blockIndex 110))) else (if i.val < 40 then (if i.val < 38 then blockIndex 111 else (if i.val
    < 39 then blockIndex 113 else blockIndex 123)) else (if i.val < 41 then blockIndex 124 else
    (if i.val < 42 then blockIndex 126 else blockIndex 130))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 132) : Fin 132 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 132) : Prop :=
  (run actions (firstRoute i).2 (i, i)).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (replayFinImage (actions g).images i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((132 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 132, firstClassCheck i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstClassPart0
  · exact firstClassPart1
  · exact firstClassPart2
  · exact firstClassPart3
  · exact firstClassPart4
  · exact firstClassPart5
  · exact firstClassPart6
  · exact firstClassPart7
  · exact firstClassPart8

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 43) : Array (Route 2) :=
  (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then RouteRow000 else RouteRow001) else (if i.val < 3 then RouteRow005 else (if i.val < 4
    then RouteRow006 else RouteRow007))) else (if i.val < 7 then (if i.val < 6 then RouteRow008
    else RouteRow011) else (if i.val < 8 then RouteRow012 else (if i.val < 9 then RouteRow013
    else RouteRow027)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then
    RouteRow028 else RouteRow030) else (if i.val < 13 then RouteRow034 else (if i.val < 14 then
    RouteRow035 else RouteRow036))) else (if i.val < 18 then (if i.val < 16 then RouteRow037
    else (if i.val < 17 then RouteRow038 else RouteRow039)) else (if i.val < 19 then RouteRow044
    else (if i.val < 20 then RouteRow045 else RouteRow046))))) else (if i.val < 32 then (if
    i.val < 26 then (if i.val < 23 then (if i.val < 22 then RouteRow047 else RouteRow048) else
    (if i.val < 24 then RouteRow049 else (if i.val < 25 then RouteRow050 else RouteRow051)))
    else (if i.val < 29 then (if i.val < 27 then RouteRow059 else (if i.val < 28 then
    RouteRow060 else RouteRow061)) else (if i.val < 30 then RouteRow062 else (if i.val < 31 then
    RouteRow066 else RouteRow100)))) else (if i.val < 37 then (if i.val < 34 then (if i.val < 33
    then RouteRow101 else RouteRow105) else (if i.val < 35 then RouteRow107 else (if i.val < 36
    then RouteRow108 else RouteRow110))) else (if i.val < 40 then (if i.val < 38 then
    RouteRow111 else (if i.val < 39 then RouteRow113 else RouteRow123)) else (if i.val < 41 then
    RouteRow124 else (if i.val < 42 then RouteRow126 else RouteRow130))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 43) (j : Fin 132) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 43) (j : Fin 132)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val → gluingEither (present := flagsPresent) (blockIndex index, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 132)
    (hb : bases a = blockIndex index) (hr : routeRows a = row) :
    gluingEither (present := flagsPresent) (bases a, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  have hi : index ≤ j.val := by
    rw [hb] at h
    change (blockIndex index).val ≤ j.val at h
    simpa only [blockIndex_value index bound] using h
  unfold rowRoute
  rw [hb, hr, blockIndex_value index bound]
  exact valid hi

theorem rowKeys_eq (a : Fin 43) (j : Fin 132) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) (bases a, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 1 _ h (RouteRow001Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 5 _ h (RouteRow005Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 8 _ h (RouteRow008Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 11 _ h (RouteRow011Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ h (RouteRow027Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ h (RouteRow028Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 30 _ h (RouteRow030Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 34 _ h (RouteRow034Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ h (RouteRow036Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ h (RouteRow038Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ h (RouteRow039Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 44 _ h (RouteRow044Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 45 _ h (RouteRow045Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 46 _ h (RouteRow046Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 47 _ h (RouteRow047Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 48 _ h (RouteRow048Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 49 _ h (RouteRow049Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 50 _ h (RouteRow050Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 59 _ h (RouteRow059Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 60 _ h (RouteRow060Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ h (RouteRow061Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 62 _ h (RouteRow062Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ h (RouteRow066Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 100 _ h (RouteRow100Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 101 _ h (RouteRow101Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 105 _ h (RouteRow105Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 107 _ h (RouteRow107Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 108 _ h (RouteRow108Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 110 _ h (RouteRow110Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 111 _ h (RouteRow111Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 113 _ h (RouteRow113Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 123 _ h (RouteRow123Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ h (RouteRow124Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 126 _ h (RouteRow126Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 130 _ h (RouteRow130Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 132) : Fin 132 := (run actions (firstRoute i).2 (j, j)).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 132) : Fin 132 :=
  ⟨(runPacked 132 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 132,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 132) : fastColumn i j = firstColumn i j := by
  have h := (runPacked_eq packedImages imageTable packedImages_eq (firstRoute i).2 j j).trans
    (runNat_eq actions imageTable imageTable_eq (firstRoute i).2 (j, j))
  apply Fin.ext
  change (runPacked 132 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 132 = _
  rw [h]
  exact Nat.mod_eq_of_lt (firstColumn i j).isLt

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 132) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 132) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 132) (h : firstBase i ≤ firstBase j) :
    gluingEither (present := flagsPresent) (i, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (rowRoute (firstRoute i).1 (firstColumn i j))).keys := by
  have hs := run_preserves_class actions firstBase (fun g i => (firstClassAll i).2.2 g)
    (firstRoute i).2 j
  have hleader : firstBase i ≤ firstBase (firstColumn i j) := hs ▸ h
  have heligible := hleader.trans (firstClassAll (firstColumn i j)).2.1
  exact gluingEither_of_cell actions (firstRoute i).2 i j _ (Fin.ext (firstClassAll i).1) _
    (rowKeys_eq _ _ heligible)

theorem keys_eq (i j : Fin 132) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i, j) (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block110
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block110 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block110



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block110.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block110.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block110.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block110.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block110.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block110.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block110.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block110.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block110.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block110
end
end
end
