/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
344. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block344.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block344



open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 1 → ℕ := ![
    (certificateNumeral% "932541524940881858609575990344902848167701417419816414318930358453620\
    4038175207446987624269355044829170938431895722627625532625027384313652171456888917982692\
    7106302066573548236905612590276293410513222608627456371144280389376605189889176766882628\
    8666156856647584526119570809736274015399469602380333877405686571962262146385152817542555\
    7362331627127958962003504677733353906361383098716065461366477893632105357860599455561264\
    0422940837095673928052548533478530181410681589096367869637762953514425988471903248558158\
    3781285793939835520873972175146645259728886552411079871350536973150146086776843313975149\
    5461225137357982482790467234201878526966401884033594362387313726709971745901588084607171\
    6691225126379090303380003561767523782303379137628921553565132126834332525287444900006489\
    128082194429729393047930818649680725322761728")]

theorem packedPart0 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart17 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart18 :
    ∀ (g : Fin 1) (i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 1) : ∀ i : Fin 302,
    packedImage 9 (packedImages g) i.val = (imageTable g)[i.val]! := by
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
  · exact packedPart9 g
  · exact packedPart10 g
  · exact packedPart11 g
  · exact packedPart12 g
  · exact packedPart13 g
  · exact packedPart14 g
  · exact packedPart15 g
  · exact packedPart16 g
  · exact packedPart17 g
  · exact packedPart18 g

end EN.Certificate.ReplayFlagActions.Block344
end

/- EN.Certificate.ReplayFlagActions.Block344.Representatives9984.Proofs -/
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9984


open EN.Certificate.ReplayGluingRows.Block344

/-- The serialized canonical patterns for active graph mask 9984. -/
noncomputable def keys9984 : List PatternKey := [⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9984. -/
noncomputable def witnesses9984 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20297,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
    (EN.Certificate.SharedKeys.v29833,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9984 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    166) =
    some keys9984 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 166) (flagsPresent _)
      (flagsPresent _) witnesses9984 keys9984 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9984. -/
noncomputable def representative9984 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 166), keys9984, rep9984⟩

/-- The serialized canonical patterns for active graph mask 9985. -/
noncomputable def keys9985 : List PatternKey := [⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9985. -/
noncomputable def witnesses9985 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20278,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29822,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9985 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    167) =
    some keys9985 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 167) (flagsPresent _)
      (flagsPresent _) witnesses9985 keys9985 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9985. -/
noncomputable def representative9985 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 167), keys9985, rep9985⟩

/-- The serialized canonical patterns for active graph mask 9986. -/
noncomputable def keys9986 : List PatternKey := [⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9986. -/
noncomputable def witnesses9986 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20291,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29823,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]

theorem rep9986 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    168) =
    some keys9986 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 168) (flagsPresent _)
      (flagsPresent _) witnesses9986 keys9986 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9986. -/
noncomputable def representative9986 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 168), keys9986, rep9986⟩

/-- The serialized canonical patterns for active graph mask 9987. -/
noncomputable def keys9987 : List PatternKey := [⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9987. -/
noncomputable def witnesses9987 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20298,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29835,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9987 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    169) =
    some keys9987 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 169) (flagsPresent _)
      (flagsPresent _) witnesses9987 keys9987 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9987. -/
noncomputable def representative9987 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 169), keys9987, rep9987⟩

/-- The serialized canonical patterns for active graph mask 9988. -/
noncomputable def keys9988 : List PatternKey := [⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9988. -/
noncomputable def witnesses9988 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20301,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29838,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9988 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    170) =
    some keys9988 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 170) (flagsPresent _)
      (flagsPresent _) witnesses9988 keys9988 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9988. -/
noncomputable def representative9988 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 170), keys9988, rep9988⟩

/-- The serialized canonical patterns for active graph mask 9989. -/
noncomputable def keys9989 : List PatternKey := [⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9989. -/
noncomputable def witnesses9989 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20300,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29836,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9989 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    171) =
    some keys9989 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 171) (flagsPresent _)
      (flagsPresent _) witnesses9989 keys9989 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9989. -/
noncomputable def representative9989 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 171), keys9989, rep9989⟩

/-- The serialized canonical patterns for active graph mask 9990. -/
noncomputable def keys9990 : List PatternKey := [⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9990. -/
noncomputable def witnesses9990 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20302,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
    (EN.Certificate.SharedKeys.v29837,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]

theorem rep9990 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    172) =
    some keys9990 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 172) (flagsPresent _)
      (flagsPresent _) witnesses9990 keys9990 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9990. -/
noncomputable def representative9990 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 172), keys9990, rep9990⟩

/-- The serialized canonical patterns for active graph mask 9991. -/
noncomputable def keys9991 : List PatternKey := [⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9991. -/
noncomputable def witnesses9991 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23691,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33520,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9991 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    173) =
    some keys9991 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 173) (flagsPresent _)
      (flagsPresent _) witnesses9991 keys9991 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9991. -/
noncomputable def representative9991 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 173), keys9991, rep9991⟩

/-- The serialized canonical patterns for active graph mask 9992. -/
noncomputable def keys9992 : List PatternKey := [⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9992. -/
noncomputable def witnesses9992 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23705,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
    (EN.Certificate.SharedKeys.v33540,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9992 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    174) =
    some keys9992 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 174) (flagsPresent _)
      (flagsPresent _) witnesses9992 keys9992 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9992. -/
noncomputable def representative9992 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 174), keys9992, rep9992⟩

/-- The serialized canonical patterns for active graph mask 9993. -/
noncomputable def keys9993 : List PatternKey := [⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9993. -/
noncomputable def witnesses9993 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23698,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33530,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9993 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    175) =
    some keys9993 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 175) (flagsPresent _)
      (flagsPresent _) witnesses9993 keys9993 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9993. -/
noncomputable def representative9993 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 175), keys9993, rep9993⟩

/-- The serialized canonical patterns for active graph mask 9994. -/
noncomputable def keys9994 : List PatternKey := [⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9994. -/
noncomputable def witnesses9994 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23706,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33541,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9994 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    176) =
    some keys9994 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 176) (flagsPresent _)
      (flagsPresent _) witnesses9994 keys9994 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9994. -/
noncomputable def representative9994 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 176), keys9994, rep9994⟩

/-- The serialized canonical patterns for active graph mask 9995. -/
noncomputable def keys9995 : List PatternKey := [⟨7, 40566, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9995. -/
noncomputable def witnesses9995 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23709,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33547,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9995 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    177) =
    some keys9995 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 177) (flagsPresent _)
      (flagsPresent _) witnesses9995 keys9995 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9995. -/
noncomputable def representative9995 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 177), keys9995, rep9995⟩

/-- The serialized canonical patterns for active graph mask 9996. -/
noncomputable def keys9996 : List PatternKey := [⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9996. -/
noncomputable def witnesses9996 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23710,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33544,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9996 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    178) =
    some keys9996 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 178) (flagsPresent _)
      (flagsPresent _) witnesses9996 keys9996 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9996. -/
noncomputable def representative9996 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 178), keys9996, rep9996⟩

/-- The serialized canonical patterns for active graph mask 9997. -/
noncomputable def keys9997 : List PatternKey := [⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9997. -/
noncomputable def witnesses9997 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23708,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33543,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9997 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    179) =
    some keys9997 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 179) (flagsPresent _)
      (flagsPresent _) witnesses9997 keys9997 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9997. -/
noncomputable def representative9997 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 179), keys9997, rep9997⟩

/-- The serialized canonical patterns for active graph mask 9998. -/
noncomputable def keys9998 : List PatternKey := [⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48828, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9998. -/
noncomputable def witnesses9998 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23711,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
    (EN.Certificate.SharedKeys.v33545,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]

theorem rep9998 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    180) =
    some keys9998 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 180) (flagsPresent _)
      (flagsPresent _) witnesses9998 keys9998 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9998. -/
noncomputable def representative9998 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 180), keys9998, rep9998⟩

/-- The serialized canonical patterns for active graph mask 9999. -/
noncomputable def keys9999 : List PatternKey := [⟨7, 40574, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 9999. -/
noncomputable def witnesses9999 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23839,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33676,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep9999 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56, blockIndex
    181) =
    some keys9999 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 181) (flagsPresent _)
      (flagsPresent _) witnesses9999 keys9999 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 9999. -/
noncomputable def representative9999 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 181), keys9999, rep9999⟩

/-- The serialized canonical patterns for active graph mask 10000. -/
noncomputable def keys10000 : List PatternKey := [⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10000. -/
noncomputable def witnesses10000 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23853,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
    (EN.Certificate.SharedKeys.v33696,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10000 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 182) =
    some keys10000 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 182) (flagsPresent _)
      (flagsPresent _) witnesses10000 keys10000 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10000. -/
noncomputable def representative10000 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 182), keys10000, rep10000⟩

/-- The serialized canonical patterns for active graph mask 10001. -/
noncomputable def keys10001 : List PatternKey := [⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10001. -/
noncomputable def witnesses10001 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23846,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33686,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10001 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 183) =
    some keys10001 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 183) (flagsPresent _)
      (flagsPresent _) witnesses10001 keys10001 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10001. -/
noncomputable def representative10001 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 183), keys10001, rep10001⟩

/-- The serialized canonical patterns for active graph mask 10002. -/
noncomputable def keys10002 : List PatternKey := [⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10002. -/
noncomputable def witnesses10002 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23846,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove276),
    (EN.Certificate.SharedKeys.v33665,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10002 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 184) =
    some keys10002 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 184) (flagsPresent _)
      (flagsPresent _) witnesses10002 keys10002 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10002. -/
noncomputable def representative10002 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 184), keys10002, rep10002⟩

/-- The serialized canonical patterns for active graph mask 10003. -/
noncomputable def keys10003 : List PatternKey := [⟨7, 40574, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10003. -/
noncomputable def witnesses10003 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23854,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33697,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10003 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 185) =
    some keys10003 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 185) (flagsPresent _)
      (flagsPresent _) witnesses10003 keys10003 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10003. -/
noncomputable def representative10003 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 185), keys10003, rep10003⟩

/-- The serialized canonical patterns for active graph mask 10004. -/
noncomputable def keys10004 : List PatternKey := [⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10004. -/
noncomputable def witnesses10004 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23857,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33703,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10004 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 186) =
    some keys10004 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 186) (flagsPresent _)
      (flagsPresent _) witnesses10004 keys10004 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10004. -/
noncomputable def representative10004 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 186), keys10004, rep10004⟩

/-- The serialized canonical patterns for active graph mask 10005. -/
noncomputable def keys10005 : List PatternKey := [⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10005. -/
noncomputable def witnesses10005 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23857,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove276),
    (EN.Certificate.SharedKeys.v33700,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10005 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 187) =
    some keys10005 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 187) (flagsPresent _)
      (flagsPresent _) witnesses10005 keys10005 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10005. -/
noncomputable def representative10005 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 187), keys10005, rep10005⟩

/-- The serialized canonical patterns for active graph mask 10006. -/
noncomputable def keys10006 : List PatternKey := [⟨7, 40574, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10006. -/
noncomputable def witnesses10006 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23856,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33699,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10006 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 188) =
    some keys10006 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 188) (flagsPresent _)
      (flagsPresent _) witnesses10006 keys10006 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10006. -/
noncomputable def representative10006 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 188), keys10006, rep10006⟩

/-- The serialized canonical patterns for active graph mask 10007. -/
noncomputable def keys10007 : List PatternKey := [⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10007. -/
noncomputable def witnesses10007 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v23858,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
    (EN.Certificate.SharedKeys.v33701,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]

theorem rep10007 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 189) =
    some keys10007 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 189) (flagsPresent _)
      (flagsPresent _) witnesses10007 keys10007 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10007. -/
noncomputable def representative10007 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 189), keys10007, rep10007⟩

/-- The serialized canonical patterns for active graph mask 10008. -/
noncomputable def keys10008 : List PatternKey := [⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10008. -/
noncomputable def witnesses10008 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20492,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v30000,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10008 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 190) =
    some keys10008 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 190) (flagsPresent _)
      (flagsPresent _) witnesses10008 keys10008 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10008. -/
noncomputable def representative10008 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 190), keys10008, rep10008⟩

/-- The serialized canonical patterns for active graph mask 10009. -/
noncomputable def keys10009 : List PatternKey := [⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10009. -/
noncomputable def witnesses10009 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20496,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
    (EN.Certificate.SharedKeys.v30009,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10009 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 191) =
    some keys10009 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 191) (flagsPresent _)
      (flagsPresent _) witnesses10009 keys10009 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10009. -/
noncomputable def representative10009 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 191), keys10009, rep10009⟩

/-- The serialized canonical patterns for active graph mask 10010. -/
noncomputable def keys10010 : List PatternKey := [⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10010. -/
noncomputable def witnesses10010 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20488,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v29990,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10010 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 192) =
    some keys10010 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 192) (flagsPresent _)
      (flagsPresent _) witnesses10010 keys10010 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10010. -/
noncomputable def representative10010 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 192), keys10010, rep10010⟩

/-- The serialized canonical patterns for active graph mask 10011. -/
noncomputable def keys10011 : List PatternKey := [⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10011. -/
noncomputable def witnesses10011 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20468,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v30010,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10011 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 193) =
    some keys10011 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 193) (flagsPresent _)
      (flagsPresent _) witnesses10011 keys10011 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10011. -/
noncomputable def representative10011 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 193), keys10011, rep10011⟩

/-- The serialized canonical patterns for active graph mask 10012. -/
noncomputable def keys10012 : List PatternKey := [⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10012. -/
noncomputable def witnesses10012 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20497,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v30014,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10012 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 194) =
    some keys10012 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 194) (flagsPresent _)
      (flagsPresent _) witnesses10012 keys10012 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10012. -/
noncomputable def representative10012 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 194), keys10012, rep10012⟩

/-- The serialized canonical patterns for active graph mask 10013. -/
noncomputable def keys10013 : List PatternKey := [⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10013. -/
noncomputable def witnesses10013 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20483,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
    (EN.Certificate.SharedKeys.v30011,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10013 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 195) =
    some keys10013 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 195) (flagsPresent _)
      (flagsPresent _) witnesses10013 keys10013 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10013. -/
noncomputable def representative10013 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 195), keys10013, rep10013⟩

/-- The serialized canonical patterns for active graph mask 10014. -/
noncomputable def keys10014 : List PatternKey := [⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10014. -/
noncomputable def witnesses10014 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20475,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v29993,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]

theorem rep10014 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 196) =
    some keys10014 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 196) (flagsPresent _)
      (flagsPresent _) witnesses10014 keys10014 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10014. -/
noncomputable def representative10014 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 196), keys10014, rep10014⟩

/-- The serialized canonical patterns for active graph mask 10015. -/
noncomputable def keys10015 : List PatternKey := [⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44924, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

/-- The checked relabeling witnesses stored with local entry 10015. -/
noncomputable def witnesses10015 : List (VerifiedReplayKey × CheckedMaskMove) := [
    (EN.Certificate.SharedKeys.v20498,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
    (EN.Certificate.SharedKeys.v30012,
    EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]

theorem rep10015 : VerifiedFlagAction.gluing (present := flagsPresent) (blockIndex 56,
    blockIndex 197) =
    some keys10015 := by
  have h : treeMaskGluingCellOK block root (blockIndex 56) (blockIndex 197) (flagsPresent _)
      (flagsPresent _) witnesses10015 keys10015 = true := by decide +kernel
  obtain ⟨F, G, hf, hg, he⟩ := treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ h
  rw [decodeFlag_eq_prepared _ _ (flagsPresent _)] at hf hg
  cases Option.some.inj hf
  cases Option.some.inj hg
  exact he

/-- The checked representative for flag-pair orbit 10015. -/
noncomputable def representative10015 : VerifiedFlagAction.Representative block root flagsPresent :=
  ⟨(blockIndex 56, blockIndex 197), keys10015, rep10015⟩

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  #[representative9984, representative9985, representative9986, representative9987,
    representative9988, representative9989, representative9990, representative9991,
    representative9992, representative9993, representative9994, representative9995,
    representative9996, representative9997, representative9998, representative9999,
    representative10000, representative10001, representative10002, representative10003,
    representative10004, representative10005, representative10006, representative10007,
    representative10008, representative10009, representative10010, representative10011,
    representative10012, representative10013, representative10014, representative10015]

end EN.Certificate.ReplayFlagActions.Block344.Representatives9984
end
