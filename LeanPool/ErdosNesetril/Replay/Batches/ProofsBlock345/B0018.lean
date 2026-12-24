/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P042

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0018 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13280


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 137), ByShape.mark86, ByShape.mark137, ByShape.template117, [
      (EN.Certificate.SharedKeys.v32832,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v39409,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 138), ByShape.mark86, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 139), ByShape.mark86, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 140), ByShape.mark86, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 141), ByShape.mark86, ByShape.mark141, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 142), ByShape.mark86, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 143), ByShape.mark86, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 144), ByShape.mark86, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 145), ByShape.mark86, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 146), ByShape.mark86, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 147), ByShape.mark86, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 148), ByShape.mark86, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 149), ByShape.mark86, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 150), ByShape.mark86, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), ByShape.mark86, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), ByShape.mark86, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 153), ByShape.mark86, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 154), ByShape.mark86, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), ByShape.mark86, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), ByShape.mark86, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), ByShape.mark86, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), ByShape.mark86, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 159), ByShape.mark86, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), ByShape.mark86, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), ByShape.mark86, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), ByShape.mark86, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), ByShape.mark86, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), ByShape.mark86, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), ByShape.mark86, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 86), (blockIndex 166), ByShape.mark86, ByShape.mark166, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), ByShape.mark86, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), ByShape.mark86, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13280
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13312


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 169), ByShape.mark86, ByShape.mark169, ByShape.template120, [
      (EN.Certificate.SharedKeys.v34373,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v40327,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), ByShape.mark86, ByShape.mark170, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), ByShape.mark86, ByShape.mark171, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), ByShape.mark86, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 173), ByShape.mark86, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), ByShape.mark86, ByShape.mark174, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), ByShape.mark86, ByShape.mark175, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), ByShape.mark86, ByShape.mark176, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), ByShape.mark86, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), ByShape.mark86, ByShape.mark178, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 86), (blockIndex 179), ByShape.mark86, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), ByShape.mark86, ByShape.mark180, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), ByShape.mark86, ByShape.mark181, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), ByShape.mark86, ByShape.mark182, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), ByShape.mark86, ByShape.mark183, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), ByShape.mark86, ByShape.mark184, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 185), ByShape.mark86, ByShape.mark185, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 186), ByShape.mark86, ByShape.mark186, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), ByShape.mark86, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), ByShape.mark86, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), ByShape.mark86, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), ByShape.mark86, ByShape.mark190, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 86), (blockIndex 191), ByShape.mark86, ByShape.mark191, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), ByShape.mark86, ByShape.mark192, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), ByShape.mark86, ByShape.mark193, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), ByShape.mark86, ByShape.mark194, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), ByShape.mark86, ByShape.mark195, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), ByShape.mark86, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), ByShape.mark86, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), ByShape.mark86, ByShape.mark198, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), ByShape.mark86, ByShape.mark199, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), ByShape.mark86, ByShape.mark200, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13312
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13344


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 201), ByShape.mark86, ByShape.mark201, ByShape.template124, [
      (EN.Certificate.SharedKeys.v32844,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
      (EN.Certificate.SharedKeys.v39427,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), ByShape.mark86, ByShape.mark202, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), ByShape.mark86, ByShape.mark203, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), ByShape.mark86, ByShape.mark204, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 86), (blockIndex 205), ByShape.mark86, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), ByShape.mark86, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), ByShape.mark86, ByShape.mark207, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), ByShape.mark86, ByShape.mark208, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), ByShape.mark86, ByShape.mark209, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), ByShape.mark86, ByShape.mark210, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 211), ByShape.mark86, ByShape.mark211, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), ByShape.mark86, ByShape.mark212, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), ByShape.mark86, ByShape.mark213, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), ByShape.mark86, ByShape.mark214, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), ByShape.mark86, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), ByShape.mark86, ByShape.mark216, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 217), ByShape.mark86, ByShape.mark217, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 218), ByShape.mark86, ByShape.mark218, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), ByShape.mark86, ByShape.mark219, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), ByShape.mark86, ByShape.mark220, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), ByShape.mark86, ByShape.mark221, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), ByShape.mark86, ByShape.mark222, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 86), (blockIndex 223), ByShape.mark86, ByShape.mark223, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), ByShape.mark86, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), ByShape.mark86, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), ByShape.mark86, ByShape.mark226, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), ByShape.mark86, ByShape.mark227, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 228), ByShape.mark86, ByShape.mark228, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 86), (blockIndex 229), ByShape.mark86, ByShape.mark229, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 230), ByShape.mark86, ByShape.mark230, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 231), ByShape.mark86, ByShape.mark231, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 232), ByShape.mark86, ByShape.mark232, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13344
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13376


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 233), ByShape.mark86, ByShape.mark233, ByShape.template127, [
      (EN.Certificate.SharedKeys.v30234,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
      (EN.Certificate.SharedKeys.v37813,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 86), (blockIndex 234), ByShape.mark86, ByShape.mark234, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 235), ByShape.mark86, ByShape.mark235, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 236), ByShape.mark86, ByShape.mark236, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 237), ByShape.mark86, ByShape.mark237, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 238), ByShape.mark86, ByShape.mark238, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 239), ByShape.mark86, ByShape.mark239, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 240), ByShape.mark86, ByShape.mark240, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 241), ByShape.mark86, ByShape.mark241, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 242), ByShape.mark86, ByShape.mark242, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 243), ByShape.mark86, ByShape.mark243, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 86), (blockIndex 244), ByShape.mark86, ByShape.mark244, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 245), ByShape.mark86, ByShape.mark245, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 246), ByShape.mark86, ByShape.mark246, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 247), ByShape.mark86, ByShape.mark247, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 248), ByShape.mark86, ByShape.mark248, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 249), ByShape.mark86, ByShape.mark249, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 250), ByShape.mark86, ByShape.mark250, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 251), ByShape.mark86, ByShape.mark251, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 252), ByShape.mark86, ByShape.mark252, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 253), ByShape.mark86, ByShape.mark253, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 254), ByShape.mark86, ByShape.mark254, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 86), (blockIndex 255), ByShape.mark86, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 256), ByShape.mark86, ByShape.mark256, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 86), (blockIndex 257), ByShape.mark86, ByShape.mark257, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 258), ByShape.mark86, ByShape.mark258, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 86), (blockIndex 259), ByShape.mark86, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 260), ByShape.mark86, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 261), ByShape.mark86, ByShape.mark261, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 262), ByShape.mark86, ByShape.mark262, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 86), (blockIndex 263), ByShape.mark86, ByShape.mark263, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 86), (blockIndex 264), ByShape.mark86, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13376
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13408


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 265), ByShape.mark86, ByShape.mark265, ByShape.template131, [
      (EN.Certificate.SharedKeys.v41080,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
      (EN.Certificate.SharedKeys.v42294,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 86), (blockIndex 266), ByShape.mark86, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 267), ByShape.mark86, ByShape.mark267, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
       (EN.Certificate.SharedKeys.v42311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 86), (blockIndex 268), ByShape.mark86, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 269), ByShape.mark86, ByShape.mark269, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 270), ByShape.mark86, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 271), ByShape.mark86, ByShape.mark271, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
       (EN.Certificate.SharedKeys.v42331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 272), ByShape.mark86, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 86), (blockIndex 273), ByShape.mark86, ByShape.mark273, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 86), (blockIndex 274), ByShape.mark86, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 275), ByShape.mark86, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 276), ByShape.mark86, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 277), ByShape.mark86, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 278), ByShape.mark86, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 279), ByShape.mark86, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 280), ByShape.mark86, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 281), ByShape.mark86, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 282), ByShape.mark86, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 283), ByShape.mark86, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 86), (blockIndex 284), ByShape.mark86, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 285), ByShape.mark86, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 286), ByShape.mark86, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 287), ByShape.mark86, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 288), ByShape.mark86, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 289), ByShape.mark86, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 290), ByShape.mark86, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 291), ByShape.mark86, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 292), ByShape.mark86, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 293), ByShape.mark86, ByShape.mark293, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 294), ByShape.mark86, ByShape.mark294, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 86), (blockIndex 295), ByShape.mark86, ByShape.mark295, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 296), ByShape.mark86, ByShape.mark296, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13408
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1344


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 167), ByShape.mark7, ByShape.mark167, ByShape.template147, [
      (EN.Certificate.SharedKeys.v14088,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), ByShape.mark7, ByShape.mark168, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), ByShape.mark7, ByShape.mark169, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), ByShape.mark7, ByShape.mark170, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 171), ByShape.mark7, ByShape.mark171, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), ByShape.mark7, ByShape.mark172, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), ByShape.mark7, ByShape.mark173, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), ByShape.mark7, ByShape.mark174, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 175), ByShape.mark7, ByShape.mark175, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), ByShape.mark7, ByShape.mark176, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), ByShape.mark7, ByShape.mark177, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 178), ByShape.mark7, ByShape.mark178, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), ByShape.mark7, ByShape.mark179, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), ByShape.mark7, ByShape.mark180, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), ByShape.mark7, ByShape.mark181, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), ByShape.mark7, ByShape.mark182, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 183), ByShape.mark7, ByShape.mark183, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), ByShape.mark7, ByShape.mark184, ByShape.template148, [
       (EN.Certificate.SharedKeys.v02919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), ByShape.mark7, ByShape.mark185, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), ByShape.mark7, ByShape.mark186, ByShape.template149, [
       (EN.Certificate.SharedKeys.v08780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), ByShape.mark7, ByShape.mark187, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), ByShape.mark7, ByShape.mark188, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), ByShape.mark7, ByShape.mark189, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), ByShape.mark7, ByShape.mark190, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), ByShape.mark7, ByShape.mark191, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), ByShape.mark7, ByShape.mark192, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), ByShape.mark7, ByShape.mark193, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), ByShape.mark7, ByShape.mark194, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), ByShape.mark7, ByShape.mark195, ByShape.template150, [
       (EN.Certificate.SharedKeys.v10137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), ByShape.mark7, ByShape.mark196, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), ByShape.mark7, ByShape.mark197, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), ByShape.mark7, ByShape.mark198, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13440


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 297), ByShape.mark86, ByShape.mark297, ByShape.template134, [
      (EN.Certificate.SharedKeys.v41307,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
      (EN.Certificate.SharedKeys.v42618,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 298), ByShape.mark86, ByShape.mark298, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 299), ByShape.mark86, ByShape.mark299, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 300), ByShape.mark86, ByShape.mark300, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 301), ByShape.mark86, ByShape.mark301, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 302), ByShape.mark86, ByShape.mark302, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 303), ByShape.mark86, ByShape.mark303, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 304), ByShape.mark86, ByShape.mark304, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 86), (blockIndex 305), ByShape.mark86, ByShape.mark305, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 306), ByShape.mark86, ByShape.mark306, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 307), ByShape.mark86, ByShape.mark307, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 308), ByShape.mark86, ByShape.mark308, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 309), ByShape.mark86, ByShape.mark309, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 310), ByShape.mark86, ByShape.mark310, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 311), ByShape.mark86, ByShape.mark311, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 312), ByShape.mark86, ByShape.mark312, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 313), ByShape.mark86, ByShape.mark313, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 314), ByShape.mark86, ByShape.mark314, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 315), ByShape.mark86, ByShape.mark315, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 86), (blockIndex 316), ByShape.mark86, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 86), (blockIndex 317), ByShape.mark86, ByShape.mark317, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1191)]⟩,
     ⟨(blockIndex 86), (blockIndex 318), ByShape.mark86, ByShape.mark318, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 86), (blockIndex 319), ByShape.mark86, ByShape.mark319, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1191)]⟩,
     ⟨(blockIndex 86), (blockIndex 320), ByShape.mark86, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 86), (blockIndex 321), ByShape.mark86, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 86), (blockIndex 322), ByShape.mark86, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 86), (blockIndex 323), ByShape.mark86, ByShape.mark323, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 86), (blockIndex 324), ByShape.mark86, ByShape.mark324, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1193)]⟩,
     ⟨(blockIndex 86), (blockIndex 325), ByShape.mark86, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 86), (blockIndex 326), ByShape.mark86, ByShape.mark326, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1193)]⟩,
     ⟨(blockIndex 86), (blockIndex 327), ByShape.mark86, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 328), ByShape.mark86, ByShape.mark328, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1201)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13440
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13472


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 329), ByShape.mark86, ByShape.mark329, ByShape.template137, [
      (EN.Certificate.SharedKeys.v42044,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
      (EN.Certificate.SharedKeys.v42859,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 330), ByShape.mark86, ByShape.mark330, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1201)]⟩,
     ⟨(blockIndex 86), (blockIndex 331), ByShape.mark86, ByShape.mark331, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 332), ByShape.mark86, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 333), ByShape.mark86, ByShape.mark333, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 334), ByShape.mark86, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 86), (blockIndex 335), ByShape.mark86, ByShape.mark335, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 86), (blockIndex 336), ByShape.mark86, ByShape.mark336, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove528),
       (EN.Certificate.SharedKeys.v42845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1203)]⟩,
     ⟨(blockIndex 86), (blockIndex 337), ByShape.mark86, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 86), (blockIndex 338), ByShape.mark86, ByShape.mark338, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1203)]⟩,
     ⟨(blockIndex 89), (blockIndex 89), ByShape.mark89, ByShape.mark89, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 90), ByShape.mark89, ByShape.mark90, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 91), ByShape.mark89, ByShape.mark91, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 89), (blockIndex 92), ByShape.mark89, ByShape.mark92, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 93), ByShape.mark89, ByShape.mark93, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 94), ByShape.mark89, ByShape.mark94, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 95), ByShape.mark89, ByShape.mark95, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 96), ByShape.mark89, ByShape.mark96, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 97), ByShape.mark89, ByShape.mark97, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 98), ByShape.mark89, ByShape.mark98, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 99), ByShape.mark89, ByShape.mark99, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 100), ByShape.mark89, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 101), ByShape.mark89, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 102), ByShape.mark89, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 103), ByShape.mark89, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 89), (blockIndex 104), ByShape.mark89, ByShape.mark104, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 105), ByShape.mark89, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 106), ByShape.mark89, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 107), ByShape.mark89, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 108), ByShape.mark89, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 109), ByShape.mark89, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 110), ByShape.mark89, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13472
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13504


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 111), ByShape.mark89, ByShape.mark111, ByShape.template154, [
      (EN.Certificate.SharedKeys.v10102,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 112), ByShape.mark89, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 89), (blockIndex 113), ByShape.mark89, ByShape.mark113, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 114), ByShape.mark89, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 115), ByShape.mark89, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 116), ByShape.mark89, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 117), ByShape.mark89, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 118), ByShape.mark89, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 119), ByShape.mark89, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 120), ByShape.mark89, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 121), ByShape.mark89, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 89), (blockIndex 122), ByShape.mark89, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 123), ByShape.mark89, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 124), ByShape.mark89, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 125), ByShape.mark89, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 126), ByShape.mark89, ByShape.mark126, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 89), (blockIndex 127), ByShape.mark89, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 128), ByShape.mark89, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 129), ByShape.mark89, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 89), (blockIndex 130), ByShape.mark89, ByShape.mark130, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 89), (blockIndex 131), ByShape.mark89, ByShape.mark131, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 89), (blockIndex 132), ByShape.mark89, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 133), ByShape.mark89, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 134), ByShape.mark89, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 135), ByShape.mark89, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 136), ByShape.mark89, ByShape.mark136, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 137), ByShape.mark89, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 138), ByShape.mark89, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 139), ByShape.mark89, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 140), ByShape.mark89, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 89), (blockIndex 141), ByShape.mark89, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 142), ByShape.mark89, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13504
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13536


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 143), ByShape.mark89, ByShape.mark143, ByShape.template158, [
      (EN.Certificate.SharedKeys.v13154,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 89), (blockIndex 144), ByShape.mark89, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 145), ByShape.mark89, ByShape.mark145, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 146), ByShape.mark89, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 147), ByShape.mark89, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 148), ByShape.mark89, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 89), (blockIndex 149), ByShape.mark89, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 150), ByShape.mark89, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 89), (blockIndex 151), ByShape.mark89, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 152), ByShape.mark89, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 153), ByShape.mark89, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 154), ByShape.mark89, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 155), ByShape.mark89, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 89), (blockIndex 156), ByShape.mark89, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 89), (blockIndex 157), ByShape.mark89, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 89), (blockIndex 158), ByShape.mark89, ByShape.mark158, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 89), (blockIndex 159), ByShape.mark89, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 160), ByShape.mark89, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 89), (blockIndex 161), ByShape.mark89, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 162), ByShape.mark89, ByShape.mark162, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 163), ByShape.mark89, ByShape.mark163, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 164), ByShape.mark89, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 165), ByShape.mark89, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 89), (blockIndex 166), ByShape.mark89, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 167), ByShape.mark89, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 168), ByShape.mark89, ByShape.mark168, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 89), (blockIndex 169), ByShape.mark89, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 170), ByShape.mark89, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 89), (blockIndex 171), ByShape.mark89, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 89), (blockIndex 172), ByShape.mark89, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 173), ByShape.mark89, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 174), ByShape.mark89, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13536
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13568


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 175), ByShape.mark89, ByShape.mark175, ByShape.template162, [
      (EN.Certificate.SharedKeys.v08812,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 176), ByShape.mark89, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 177), ByShape.mark89, ByShape.mark177, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 178), ByShape.mark89, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 179), ByShape.mark89, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 180), ByShape.mark89, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 181), ByShape.mark89, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 182), ByShape.mark89, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 183), ByShape.mark89, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 184), ByShape.mark89, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 89), (blockIndex 185), ByShape.mark89, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 186), ByShape.mark89, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 89), (blockIndex 187), ByShape.mark89, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 89), (blockIndex 188), ByShape.mark89, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 89), (blockIndex 189), ByShape.mark89, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 89), (blockIndex 190), ByShape.mark89, ByShape.mark190, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 89), (blockIndex 191), ByShape.mark89, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 89), (blockIndex 192), ByShape.mark89, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 89), (blockIndex 193), ByShape.mark89, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 89), (blockIndex 194), ByShape.mark89, ByShape.mark194, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 89), (blockIndex 195), ByShape.mark89, ByShape.mark195, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 89), (blockIndex 196), ByShape.mark89, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 89), (blockIndex 197), ByShape.mark89, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 89), (blockIndex 198), ByShape.mark89, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 89), (blockIndex 199), ByShape.mark89, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 89), (blockIndex 200), ByShape.mark89, ByShape.mark200, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 89), (blockIndex 201), ByShape.mark89, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 89), (blockIndex 202), ByShape.mark89, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 89), (blockIndex 203), ByShape.mark89, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 89), (blockIndex 204), ByShape.mark89, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 89), (blockIndex 205), ByShape.mark89, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 206), ByShape.mark89, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13568
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13600


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 207), ByShape.mark89, ByShape.mark207, ByShape.template165, [
      (EN.Certificate.SharedKeys.v13203,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 208), ByShape.mark89, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 209), ByShape.mark89, ByShape.mark209, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 89), (blockIndex 210), ByShape.mark89, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 211), ByShape.mark89, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 212), ByShape.mark89, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 89), (blockIndex 213), ByShape.mark89, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 214), ByShape.mark89, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 89), (blockIndex 215), ByShape.mark89, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 216), ByShape.mark89, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 217), ByShape.mark89, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 218), ByShape.mark89, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 219), ByShape.mark89, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 220), ByShape.mark89, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 221), ByShape.mark89, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 222), ByShape.mark89, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 223), ByShape.mark89, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 89), (blockIndex 224), ByShape.mark89, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 225), ByShape.mark89, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 226), ByShape.mark89, ByShape.mark226, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 227), ByShape.mark89, ByShape.mark227, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 228), ByShape.mark89, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 229), ByShape.mark89, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 230), ByShape.mark89, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 231), ByShape.mark89, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 232), ByShape.mark89, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 233), ByShape.mark89, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 89), (blockIndex 234), ByShape.mark89, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 235), ByShape.mark89, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 236), ByShape.mark89, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 237), ByShape.mark89, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 238), ByShape.mark89, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13600
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13632


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 239), ByShape.mark89, ByShape.mark239, ByShape.template168, [
      (EN.Certificate.SharedKeys.v13709,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 240), ByShape.mark89, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 241), ByShape.mark89, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 242), ByShape.mark89, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 243), ByShape.mark89, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 89), (blockIndex 244), ByShape.mark89, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 245), ByShape.mark89, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 246), ByShape.mark89, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 247), ByShape.mark89, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 248), ByShape.mark89, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 249), ByShape.mark89, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 250), ByShape.mark89, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 251), ByShape.mark89, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 252), ByShape.mark89, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 253), ByShape.mark89, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 254), ByShape.mark89, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 89), (blockIndex 255), ByShape.mark89, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 89), (blockIndex 256), ByShape.mark89, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 89), (blockIndex 257), ByShape.mark89, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 89), (blockIndex 258), ByShape.mark89, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 89), (blockIndex 259), ByShape.mark89, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 89), (blockIndex 260), ByShape.mark89, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 89), (blockIndex 261), ByShape.mark89, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 89), (blockIndex 262), ByShape.mark89, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 89), (blockIndex 263), ByShape.mark89, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 89), (blockIndex 264), ByShape.mark89, ByShape.mark264, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 89), (blockIndex 265), ByShape.mark89, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 89), (blockIndex 266), ByShape.mark89, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 89), (blockIndex 267), ByShape.mark89, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 89), (blockIndex 268), ByShape.mark89, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 89), (blockIndex 269), ByShape.mark89, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 89), (blockIndex 270), ByShape.mark89, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13632
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13664


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 271), ByShape.mark89, ByShape.mark271, ByShape.template171, [
      (EN.Certificate.SharedKeys.v14631,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 89), (blockIndex 272), ByShape.mark89, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 89), (blockIndex 273), ByShape.mark89, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 89), (blockIndex 274), ByShape.mark89, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 275), ByShape.mark89, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 276), ByShape.mark89, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 277), ByShape.mark89, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 278), ByShape.mark89, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 89), (blockIndex 279), ByShape.mark89, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 89), (blockIndex 280), ByShape.mark89, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 89), (blockIndex 281), ByShape.mark89, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 89), (blockIndex 282), ByShape.mark89, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 283), ByShape.mark89, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 89), (blockIndex 284), ByShape.mark89, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 285), ByShape.mark89, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 286), ByShape.mark89, ByShape.mark286, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 287), ByShape.mark89, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 288), ByShape.mark89, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 89), (blockIndex 289), ByShape.mark89, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 290), ByShape.mark89, ByShape.mark290, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 291), ByShape.mark89, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 292), ByShape.mark89, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 293), ByShape.mark89, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 294), ByShape.mark89, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 89), (blockIndex 295), ByShape.mark89, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 296), ByShape.mark89, ByShape.mark296, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 297), ByShape.mark89, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 298), ByShape.mark89, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 299), ByShape.mark89, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 300), ByShape.mark89, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 301), ByShape.mark89, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 302), ByShape.mark89, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13664
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13696


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 303), ByShape.mark89, ByShape.mark303, ByShape.template174, [
      (EN.Certificate.SharedKeys.v14813,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 304), ByShape.mark89, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 89), (blockIndex 305), ByShape.mark89, ByShape.mark305, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 306), ByShape.mark89, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 89), (blockIndex 307), ByShape.mark89, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 308), ByShape.mark89, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 89), (blockIndex 309), ByShape.mark89, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 310), ByShape.mark89, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 311), ByShape.mark89, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 312), ByShape.mark89, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 313), ByShape.mark89, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 314), ByShape.mark89, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 315), ByShape.mark89, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 89), (blockIndex 316), ByShape.mark89, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 317), ByShape.mark89, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 89), (blockIndex 318), ByShape.mark89, ByShape.mark318, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 319), ByShape.mark89, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 320), ByShape.mark89, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 321), ByShape.mark89, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 322), ByShape.mark89, ByShape.mark322, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 323), ByShape.mark89, ByShape.mark323, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 324), ByShape.mark89, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 89), (blockIndex 325), ByShape.mark89, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 326), ByShape.mark89, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 89), (blockIndex 327), ByShape.mark89, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 328), ByShape.mark89, ByShape.mark328, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 89), (blockIndex 329), ByShape.mark89, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 330), ByShape.mark89, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 331), ByShape.mark89, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 332), ByShape.mark89, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 333), ByShape.mark89, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 334), ByShape.mark89, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13696
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13728


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 335), ByShape.mark89, ByShape.mark335, ByShape.template177, [
      (EN.Certificate.SharedKeys.v15354,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 336), ByShape.mark89, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 89), (blockIndex 337), ByShape.mark89, ByShape.mark337, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 89), (blockIndex 338), ByShape.mark89, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 90), (blockIndex 90), ByShape.mark90, ByShape.mark90, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 91), ByShape.mark90, ByShape.mark91, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 92), ByShape.mark90, ByShape.mark92, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 93), ByShape.mark90, ByShape.mark93, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 94), ByShape.mark90, ByShape.mark94, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 95), ByShape.mark90, ByShape.mark95, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 96), ByShape.mark90, ByShape.mark96, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 97), ByShape.mark90, ByShape.mark97, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 98), ByShape.mark90, ByShape.mark98, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 99), ByShape.mark90, ByShape.mark99, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 100), ByShape.mark90, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 101), ByShape.mark90, ByShape.mark101, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 102), ByShape.mark90, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 90), (blockIndex 103), ByShape.mark90, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 90), (blockIndex 104), ByShape.mark90, ByShape.mark104, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 105), ByShape.mark90, ByShape.mark105, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 106), ByShape.mark90, ByShape.mark106, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 107), ByShape.mark90, ByShape.mark107, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 108), ByShape.mark90, ByShape.mark108, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 109), ByShape.mark90, ByShape.mark109, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 110), ByShape.mark90, ByShape.mark110, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 111), ByShape.mark90, ByShape.mark111, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 112), ByShape.mark90, ByShape.mark112, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 90), (blockIndex 113), ByShape.mark90, ByShape.mark113, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 114), ByShape.mark90, ByShape.mark114, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 115), ByShape.mark90, ByShape.mark115, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 116), ByShape.mark90, ByShape.mark116, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 117), ByShape.mark90, ByShape.mark117, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13728
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1376


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 199), ByShape.mark7, ByShape.mark199, ByShape.template151, [
      (EN.Certificate.SharedKeys.v12656,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), ByShape.mark7, ByShape.mark200, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), ByShape.mark7, ByShape.mark201, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), ByShape.mark7, ByShape.mark202, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), ByShape.mark7, ByShape.mark203, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), ByShape.mark7, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v12668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), ByShape.mark7, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), ByShape.mark7, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), ByShape.mark7, ByShape.mark207, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), ByShape.mark7, ByShape.mark208, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), ByShape.mark7, ByShape.mark209, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), ByShape.mark7, ByShape.mark210, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 211), ByShape.mark7, ByShape.mark211, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), ByShape.mark7, ByShape.mark212, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), ByShape.mark7, ByShape.mark213, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), ByShape.mark7, ByShape.mark214, ByShape.template182, [
       (EN.Certificate.SharedKeys.v13232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), ByShape.mark7, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), ByShape.mark7, ByShape.mark216, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), ByShape.mark7, ByShape.mark217, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), ByShape.mark7, ByShape.mark218, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), ByShape.mark7, ByShape.mark219, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), ByShape.mark7, ByShape.mark220, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), ByShape.mark7, ByShape.mark221, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), ByShape.mark7, ByShape.mark222, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), ByShape.mark7, ByShape.mark223, ByShape.template183, [
       (EN.Certificate.SharedKeys.v10682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), ByShape.mark7, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), ByShape.mark7, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), ByShape.mark7, ByShape.mark226, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), ByShape.mark7, ByShape.mark227, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 228), ByShape.mark7, ByShape.mark228, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 229), ByShape.mark7, ByShape.mark229, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 230), ByShape.mark7, ByShape.mark230, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13760


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 118), ByShape.mark90, ByShape.mark118, ByShape.template181, [
      (EN.Certificate.SharedKeys.v19641,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v32645,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 119), ByShape.mark90, ByShape.mark119, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 120), ByShape.mark90, ByShape.mark120, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 121), ByShape.mark90, ByShape.mark121, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 90), (blockIndex 122), ByShape.mark90, ByShape.mark122, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 123), ByShape.mark90, ByShape.mark123, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 124), ByShape.mark90, ByShape.mark124, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 125), ByShape.mark90, ByShape.mark125, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 126), ByShape.mark90, ByShape.mark126, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 127), ByShape.mark90, ByShape.mark127, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 128), ByShape.mark90, ByShape.mark128, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 129), ByShape.mark90, ByShape.mark129, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 130), ByShape.mark90, ByShape.mark130, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 131), ByShape.mark90, ByShape.mark131, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 90), (blockIndex 132), ByShape.mark90, ByShape.mark132, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 133), ByShape.mark90, ByShape.mark133, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 134), ByShape.mark90, ByShape.mark134, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 135), ByShape.mark90, ByShape.mark135, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 136), ByShape.mark90, ByShape.mark136, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 137), ByShape.mark90, ByShape.mark137, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 138), ByShape.mark90, ByShape.mark138, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 139), ByShape.mark90, ByShape.mark139, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 140), ByShape.mark90, ByShape.mark140, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 90), (blockIndex 141), ByShape.mark90, ByShape.mark141, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 142), ByShape.mark90, ByShape.mark142, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 143), ByShape.mark90, ByShape.mark143, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 144), ByShape.mark90, ByShape.mark144, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 145), ByShape.mark90, ByShape.mark145, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 90), (blockIndex 146), ByShape.mark90, ByShape.mark146, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 147), ByShape.mark90, ByShape.mark147, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 148), ByShape.mark90, ByShape.mark148, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 149), ByShape.mark90, ByShape.mark149, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13760
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13792


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 150), ByShape.mark90, ByShape.mark150, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26796,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v38188,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 90), (blockIndex 151), ByShape.mark90, ByShape.mark151, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 152), ByShape.mark90, ByShape.mark152, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 90), (blockIndex 153), ByShape.mark90, ByShape.mark153, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 90), (blockIndex 154), ByShape.mark90, ByShape.mark154, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 90), (blockIndex 155), ByShape.mark90, ByShape.mark155, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 156), ByShape.mark90, ByShape.mark156, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 157), ByShape.mark90, ByShape.mark157, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 158), ByShape.mark90, ByShape.mark158, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 159), ByShape.mark90, ByShape.mark159, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 90), (blockIndex 160), ByShape.mark90, ByShape.mark160, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 90), (blockIndex 161), ByShape.mark90, ByShape.mark161, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 162), ByShape.mark90, ByShape.mark162, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 163), ByShape.mark90, ByShape.mark163, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 164), ByShape.mark90, ByShape.mark164, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 165), ByShape.mark90, ByShape.mark165, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 166), ByShape.mark90, ByShape.mark166, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 167), ByShape.mark90, ByShape.mark167, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 168), ByShape.mark90, ByShape.mark168, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 169), ByShape.mark90, ByShape.mark169, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 170), ByShape.mark90, ByShape.mark170, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 90), (blockIndex 171), ByShape.mark90, ByShape.mark171, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 90), (blockIndex 172), ByShape.mark90, ByShape.mark172, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 173), ByShape.mark90, ByShape.mark173, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 90), (blockIndex 174), ByShape.mark90, ByShape.mark174, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 175), ByShape.mark90, ByShape.mark175, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 176), ByShape.mark90, ByShape.mark176, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 177), ByShape.mark90, ByShape.mark177, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 90), (blockIndex 178), ByShape.mark90, ByShape.mark178, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 179), ByShape.mark90, ByShape.mark179, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 180), ByShape.mark90, ByShape.mark180, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 181), ByShape.mark90, ByShape.mark181, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13792
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13824


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 182), ByShape.mark90, ByShape.mark182, ByShape.template190, [
      (EN.Certificate.SharedKeys.v08833,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 183), ByShape.mark90, ByShape.mark183, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 184), ByShape.mark90, ByShape.mark184, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 90), (blockIndex 185), ByShape.mark90, ByShape.mark185, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 90), (blockIndex 186), ByShape.mark90, ByShape.mark186, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 187), ByShape.mark90, ByShape.mark187, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 90), (blockIndex 188), ByShape.mark90, ByShape.mark188, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 90), (blockIndex 189), ByShape.mark90, ByShape.mark189, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 90), (blockIndex 190), ByShape.mark90, ByShape.mark190, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 90), (blockIndex 191), ByShape.mark90, ByShape.mark191, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 90), (blockIndex 192), ByShape.mark90, ByShape.mark192, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 90), (blockIndex 193), ByShape.mark90, ByShape.mark193, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 90), (blockIndex 194), ByShape.mark90, ByShape.mark194, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 90), (blockIndex 195), ByShape.mark90, ByShape.mark195, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 90), (blockIndex 196), ByShape.mark90, ByShape.mark196, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 90), (blockIndex 197), ByShape.mark90, ByShape.mark197, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 90), (blockIndex 198), ByShape.mark90, ByShape.mark198, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 90), (blockIndex 199), ByShape.mark90, ByShape.mark199, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 90), (blockIndex 200), ByShape.mark90, ByShape.mark200, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 90), (blockIndex 201), ByShape.mark90, ByShape.mark201, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 90), (blockIndex 202), ByShape.mark90, ByShape.mark202, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 90), (blockIndex 203), ByShape.mark90, ByShape.mark203, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 90), (blockIndex 204), ByShape.mark90, ByShape.mark204, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 90), (blockIndex 205), ByShape.mark90, ByShape.mark205, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 206), ByShape.mark90, ByShape.mark206, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 207), ByShape.mark90, ByShape.mark207, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 208), ByShape.mark90, ByShape.mark208, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 209), ByShape.mark90, ByShape.mark209, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 210), ByShape.mark90, ByShape.mark210, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 211), ByShape.mark90, ByShape.mark211, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 212), ByShape.mark90, ByShape.mark212, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 213), ByShape.mark90, ByShape.mark213, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13824
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13856


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 214), ByShape.mark90, ByShape.mark214, ByShape.template194, [
      (EN.Certificate.SharedKeys.v30920,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
      (EN.Certificate.SharedKeys.v38982,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 90), (blockIndex 215), ByShape.mark90, ByShape.mark215, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 216), ByShape.mark90, ByShape.mark216, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 217), ByShape.mark90, ByShape.mark217, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 218), ByShape.mark90, ByShape.mark218, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 219), ByShape.mark90, ByShape.mark219, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 220), ByShape.mark90, ByShape.mark220, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 221), ByShape.mark90, ByShape.mark221, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 222), ByShape.mark90, ByShape.mark222, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 223), ByShape.mark90, ByShape.mark223, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 90), (blockIndex 224), ByShape.mark90, ByShape.mark224, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 225), ByShape.mark90, ByShape.mark225, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 226), ByShape.mark90, ByShape.mark226, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 227), ByShape.mark90, ByShape.mark227, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 228), ByShape.mark90, ByShape.mark228, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 229), ByShape.mark90, ByShape.mark229, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 230), ByShape.mark90, ByShape.mark230, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 231), ByShape.mark90, ByShape.mark231, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 232), ByShape.mark90, ByShape.mark232, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 233), ByShape.mark90, ByShape.mark233, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 90), (blockIndex 234), ByShape.mark90, ByShape.mark234, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 235), ByShape.mark90, ByShape.mark235, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 236), ByShape.mark90, ByShape.mark236, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 237), ByShape.mark90, ByShape.mark237, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 238), ByShape.mark90, ByShape.mark238, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 239), ByShape.mark90, ByShape.mark239, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 240), ByShape.mark90, ByShape.mark240, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 241), ByShape.mark90, ByShape.mark241, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 242), ByShape.mark90, ByShape.mark242, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 243), ByShape.mark90, ByShape.mark243, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 90), (blockIndex 244), ByShape.mark90, ByShape.mark244, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 245), ByShape.mark90, ByShape.mark245, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13856
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13888


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 246), ByShape.mark90, ByShape.mark246, ByShape.template198, [
      (EN.Certificate.SharedKeys.v37876,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
      (EN.Certificate.SharedKeys.v39663,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 247), ByShape.mark90, ByShape.mark247, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 248), ByShape.mark90, ByShape.mark248, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 249), ByShape.mark90, ByShape.mark249, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 250), ByShape.mark90, ByShape.mark250, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 251), ByShape.mark90, ByShape.mark251, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 252), ByShape.mark90, ByShape.mark252, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 253), ByShape.mark90, ByShape.mark253, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 254), ByShape.mark90, ByShape.mark254, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 90), (blockIndex 255), ByShape.mark90, ByShape.mark255, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 256), ByShape.mark90, ByShape.mark256, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 257), ByShape.mark90, ByShape.mark257, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 258), ByShape.mark90, ByShape.mark258, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 259), ByShape.mark90, ByShape.mark259, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 260), ByShape.mark90, ByShape.mark260, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 261), ByShape.mark90, ByShape.mark261, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 262), ByShape.mark90, ByShape.mark262, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 263), ByShape.mark90, ByShape.mark263, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 90), (blockIndex 264), ByShape.mark90, ByShape.mark264, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 265), ByShape.mark90, ByShape.mark265, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 90), (blockIndex 266), ByShape.mark90, ByShape.mark266, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 267), ByShape.mark90, ByShape.mark267, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 268), ByShape.mark90, ByShape.mark268, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 90), (blockIndex 269), ByShape.mark90, ByShape.mark269, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 90), (blockIndex 270), ByShape.mark90, ByShape.mark270, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 271), ByShape.mark90, ByShape.mark271, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 272), ByShape.mark90, ByShape.mark272, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 90), (blockIndex 273), ByShape.mark90, ByShape.mark273, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 90), (blockIndex 274), ByShape.mark90, ByShape.mark274, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 275), ByShape.mark90, ByShape.mark275, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 90), (blockIndex 276), ByShape.mark90, ByShape.mark276, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 277), ByShape.mark90, ByShape.mark277, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13888
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13920


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 278), ByShape.mark90, ByShape.mark278, ByShape.template201, [
      (EN.Certificate.SharedKeys.v27093,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
      (EN.Certificate.SharedKeys.v38947,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 279), ByShape.mark90, ByShape.mark279, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 280), ByShape.mark90, ByShape.mark280, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 90), (blockIndex 281), ByShape.mark90, ByShape.mark281, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 282), ByShape.mark90, ByShape.mark282, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 90), (blockIndex 283), ByShape.mark90, ByShape.mark283, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 90), (blockIndex 284), ByShape.mark90, ByShape.mark284, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 285), ByShape.mark90, ByShape.mark285, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 286), ByShape.mark90, ByShape.mark286, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 287), ByShape.mark90, ByShape.mark287, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 288), ByShape.mark90, ByShape.mark288, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 289), ByShape.mark90, ByShape.mark289, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 290), ByShape.mark90, ByShape.mark290, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 291), ByShape.mark90, ByShape.mark291, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 292), ByShape.mark90, ByShape.mark292, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 293), ByShape.mark90, ByShape.mark293, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 294), ByShape.mark90, ByShape.mark294, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 90), (blockIndex 295), ByShape.mark90, ByShape.mark295, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 296), ByShape.mark90, ByShape.mark296, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 297), ByShape.mark90, ByShape.mark297, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 298), ByShape.mark90, ByShape.mark298, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 299), ByShape.mark90, ByShape.mark299, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 300), ByShape.mark90, ByShape.mark300, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 301), ByShape.mark90, ByShape.mark301, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 302), ByShape.mark90, ByShape.mark302, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 303), ByShape.mark90, ByShape.mark303, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 304), ByShape.mark90, ByShape.mark304, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 90), (blockIndex 305), ByShape.mark90, ByShape.mark305, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 306), ByShape.mark90, ByShape.mark306, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 307), ByShape.mark90, ByShape.mark307, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 308), ByShape.mark90, ByShape.mark308, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 309), ByShape.mark90, ByShape.mark309, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13920
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13952


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 310), ByShape.mark90, ByShape.mark310, ByShape.template204, [
      (EN.Certificate.SharedKeys.v36854,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
      (EN.Certificate.SharedKeys.v39424,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 311), ByShape.mark90, ByShape.mark311, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 312), ByShape.mark90, ByShape.mark312, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 313), ByShape.mark90, ByShape.mark313, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 314), ByShape.mark90, ByShape.mark314, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 315), ByShape.mark90, ByShape.mark315, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 90), (blockIndex 316), ByShape.mark90, ByShape.mark316, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 317), ByShape.mark90, ByShape.mark317, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 318), ByShape.mark90, ByShape.mark318, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 319), ByShape.mark90, ByShape.mark319, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 320), ByShape.mark90, ByShape.mark320, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 321), ByShape.mark90, ByShape.mark321, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 322), ByShape.mark90, ByShape.mark322, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 323), ByShape.mark90, ByShape.mark323, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 324), ByShape.mark90, ByShape.mark324, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 325), ByShape.mark90, ByShape.mark325, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 326), ByShape.mark90, ByShape.mark326, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 90), (blockIndex 327), ByShape.mark90, ByShape.mark327, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 328), ByShape.mark90, ByShape.mark328, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 329), ByShape.mark90, ByShape.mark329, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 330), ByShape.mark90, ByShape.mark330, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 331), ByShape.mark90, ByShape.mark331, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 332), ByShape.mark90, ByShape.mark332, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 333), ByShape.mark90, ByShape.mark333, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 334), ByShape.mark90, ByShape.mark334, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 335), ByShape.mark90, ByShape.mark335, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 336), ByShape.mark90, ByShape.mark336, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 337), ByShape.mark90, ByShape.mark337, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 90), (blockIndex 338), ByShape.mark90, ByShape.mark338, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 91), (blockIndex 91), ByShape.mark91, ByShape.mark91, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 92), ByShape.mark91, ByShape.mark92, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 93), ByShape.mark91, ByShape.mark93, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13952
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0021 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13984


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 94), ByShape.mark91, ByShape.mark94, ByShape.template153, [
      (EN.Certificate.SharedKeys.v08690,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 95), ByShape.mark91, ByShape.mark95, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 96), ByShape.mark91, ByShape.mark96, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 97), ByShape.mark91, ByShape.mark97, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 98), ByShape.mark91, ByShape.mark98, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 99), ByShape.mark91, ByShape.mark99, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 100), ByShape.mark91, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 101), ByShape.mark91, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 102), ByShape.mark91, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 103), ByShape.mark91, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 91), (blockIndex 104), ByShape.mark91, ByShape.mark104, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 91), (blockIndex 105), ByShape.mark91, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 91), (blockIndex 106), ByShape.mark91, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 91), (blockIndex 107), ByShape.mark91, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 91), (blockIndex 108), ByShape.mark91, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 91), (blockIndex 109), ByShape.mark91, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 91), (blockIndex 110), ByShape.mark91, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 91), (blockIndex 111), ByShape.mark91, ByShape.mark111, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 91), (blockIndex 112), ByShape.mark91, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 91), (blockIndex 113), ByShape.mark91, ByShape.mark113, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 114), ByShape.mark91, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 115), ByShape.mark91, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 116), ByShape.mark91, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 117), ByShape.mark91, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 118), ByShape.mark91, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 119), ByShape.mark91, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 120), ByShape.mark91, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 121), ByShape.mark91, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 91), (blockIndex 122), ByShape.mark91, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 123), ByShape.mark91, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 124), ByShape.mark91, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 125), ByShape.mark91, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13984
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14016


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 126), ByShape.mark91, ByShape.mark126, ByShape.template156, [
      (EN.Certificate.SharedKeys.v11350,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 127), ByShape.mark91, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 128), ByShape.mark91, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 129), ByShape.mark91, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 130), ByShape.mark91, ByShape.mark130, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 131), ByShape.mark91, ByShape.mark131, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 91), (blockIndex 132), ByShape.mark91, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 91), (blockIndex 133), ByShape.mark91, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 91), (blockIndex 134), ByShape.mark91, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 91), (blockIndex 135), ByShape.mark91, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 91), (blockIndex 136), ByShape.mark91, ByShape.mark136, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 91), (blockIndex 137), ByShape.mark91, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 91), (blockIndex 138), ByShape.mark91, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 91), (blockIndex 139), ByShape.mark91, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 91), (blockIndex 140), ByShape.mark91, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 91), (blockIndex 141), ByShape.mark91, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 142), ByShape.mark91, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 143), ByShape.mark91, ByShape.mark143, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 91), (blockIndex 144), ByShape.mark91, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 145), ByShape.mark91, ByShape.mark145, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 146), ByShape.mark91, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 147), ByShape.mark91, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 148), ByShape.mark91, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 91), (blockIndex 149), ByShape.mark91, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 150), ByShape.mark91, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 91), (blockIndex 151), ByShape.mark91, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 152), ByShape.mark91, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 153), ByShape.mark91, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 154), ByShape.mark91, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 155), ByShape.mark91, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 156), ByShape.mark91, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 157), ByShape.mark91, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14016
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14048


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 158), ByShape.mark91, ByShape.mark158, ByShape.template159, [
      (EN.Certificate.SharedKeys.v13710,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 159), ByShape.mark91, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 160), ByShape.mark91, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 91), (blockIndex 161), ByShape.mark91, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 162), ByShape.mark91, ByShape.mark162, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 163), ByShape.mark91, ByShape.mark163, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 164), ByShape.mark91, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 165), ByShape.mark91, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 166), ByShape.mark91, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 167), ByShape.mark91, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 168), ByShape.mark91, ByShape.mark168, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 169), ByShape.mark91, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 170), ByShape.mark91, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 171), ByShape.mark91, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 91), (blockIndex 172), ByShape.mark91, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 173), ByShape.mark91, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 174), ByShape.mark91, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 175), ByShape.mark91, ByShape.mark175, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 176), ByShape.mark91, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 177), ByShape.mark91, ByShape.mark177, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 178), ByShape.mark91, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 179), ByShape.mark91, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 180), ByShape.mark91, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 181), ByShape.mark91, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 182), ByShape.mark91, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 183), ByShape.mark91, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 184), ByShape.mark91, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 91), (blockIndex 185), ByShape.mark91, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 186), ByShape.mark91, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 91), (blockIndex 187), ByShape.mark91, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 188), ByShape.mark91, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 189), ByShape.mark91, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14048
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1408


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 231), ByShape.mark7, ByShape.mark231, ByShape.template184, [
      (EN.Certificate.SharedKeys.v11380,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 232), ByShape.mark7, ByShape.mark232, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 233), ByShape.mark7, ByShape.mark233, ByShape.template184, [
       (EN.Certificate.SharedKeys.v11394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 234), ByShape.mark7, ByShape.mark234, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 235), ByShape.mark7, ByShape.mark235, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 236), ByShape.mark7, ByShape.mark236, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 237), ByShape.mark7, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 238), ByShape.mark7, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 7), (blockIndex 239), ByShape.mark7, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 240), ByShape.mark7, ByShape.mark240, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 241), ByShape.mark7, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 242), ByShape.mark7, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 243), ByShape.mark7, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v13721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 7), (blockIndex 244), ByShape.mark7, ByShape.mark244, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 245), ByShape.mark7, ByShape.mark245, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 246), ByShape.mark7, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 247), ByShape.mark7, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 248), ByShape.mark7, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 249), ByShape.mark7, ByShape.mark249, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 250), ByShape.mark7, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 251), ByShape.mark7, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 252), ByShape.mark7, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 253), ByShape.mark7, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 254), ByShape.mark7, ByShape.mark254, ByShape.template208, [
       (EN.Certificate.SharedKeys.v14170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 7), (blockIndex 255), ByShape.mark7, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 7), (blockIndex 256), ByShape.mark7, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 7), (blockIndex 257), ByShape.mark7, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 7), (blockIndex 258), ByShape.mark7, ByShape.mark258, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 259), ByShape.mark7, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 7), (blockIndex 260), ByShape.mark7, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 261), ByShape.mark7, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), ByShape.mark7, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v13582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14080


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 190), ByShape.mark91, ByShape.mark190, ByShape.template163, [
      (EN.Certificate.SharedKeys.v10059,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 191), ByShape.mark91, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 192), ByShape.mark91, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 193), ByShape.mark91, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 194), ByShape.mark91, ByShape.mark194, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 195), ByShape.mark91, ByShape.mark195, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 91), (blockIndex 196), ByShape.mark91, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 197), ByShape.mark91, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 198), ByShape.mark91, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 199), ByShape.mark91, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 200), ByShape.mark91, ByShape.mark200, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 201), ByShape.mark91, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 202), ByShape.mark91, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 203), ByShape.mark91, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 204), ByShape.mark91, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 91), (blockIndex 205), ByShape.mark91, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 206), ByShape.mark91, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 207), ByShape.mark91, ByShape.mark207, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 208), ByShape.mark91, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 209), ByShape.mark91, ByShape.mark209, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 91), (blockIndex 210), ByShape.mark91, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 211), ByShape.mark91, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 212), ByShape.mark91, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 91), (blockIndex 213), ByShape.mark91, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 214), ByShape.mark91, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 91), (blockIndex 215), ByShape.mark91, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 216), ByShape.mark91, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 217), ByShape.mark91, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 218), ByShape.mark91, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 219), ByShape.mark91, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 220), ByShape.mark91, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 221), ByShape.mark91, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14080
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14112


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 222), ByShape.mark91, ByShape.mark222, ByShape.template166, [
      (EN.Certificate.SharedKeys.v10426,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 223), ByShape.mark91, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 91), (blockIndex 224), ByShape.mark91, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 225), ByShape.mark91, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 226), ByShape.mark91, ByShape.mark226, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 227), ByShape.mark91, ByShape.mark227, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 228), ByShape.mark91, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 91), (blockIndex 229), ByShape.mark91, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 230), ByShape.mark91, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 231), ByShape.mark91, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 91), (blockIndex 232), ByShape.mark91, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 91), (blockIndex 233), ByShape.mark91, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 91), (blockIndex 234), ByShape.mark91, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 235), ByShape.mark91, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 236), ByShape.mark91, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 237), ByShape.mark91, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 238), ByShape.mark91, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 91), (blockIndex 239), ByShape.mark91, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 91), (blockIndex 240), ByShape.mark91, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 241), ByShape.mark91, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 91), (blockIndex 242), ByShape.mark91, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 91), (blockIndex 243), ByShape.mark91, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 91), (blockIndex 244), ByShape.mark91, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 245), ByShape.mark91, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 246), ByShape.mark91, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 247), ByShape.mark91, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 248), ByShape.mark91, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 91), (blockIndex 249), ByShape.mark91, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 250), ByShape.mark91, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 251), ByShape.mark91, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 252), ByShape.mark91, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 91), (blockIndex 253), ByShape.mark91, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14112
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14144


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 254), ByShape.mark91, ByShape.mark254, ByShape.template169, [
      (EN.Certificate.SharedKeys.v14096,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 91), (blockIndex 255), ByShape.mark91, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 256), ByShape.mark91, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 257), ByShape.mark91, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 91), (blockIndex 258), ByShape.mark91, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 259), ByShape.mark91, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 260), ByShape.mark91, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 261), ByShape.mark91, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 91), (blockIndex 262), ByShape.mark91, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 91), (blockIndex 263), ByShape.mark91, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 91), (blockIndex 264), ByShape.mark91, ByShape.mark264, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 265), ByShape.mark91, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 266), ByShape.mark91, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 91), (blockIndex 267), ByShape.mark91, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 91), (blockIndex 268), ByShape.mark91, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 269), ByShape.mark91, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 270), ByShape.mark91, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 91), (blockIndex 271), ByShape.mark91, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 91), (blockIndex 272), ByShape.mark91, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 273), ByShape.mark91, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 91), (blockIndex 274), ByShape.mark91, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 275), ByShape.mark91, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 276), ByShape.mark91, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 277), ByShape.mark91, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 278), ByShape.mark91, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 279), ByShape.mark91, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 280), ByShape.mark91, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 91), (blockIndex 281), ByShape.mark91, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 282), ByShape.mark91, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 283), ByShape.mark91, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 91), (blockIndex 284), ByShape.mark91, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 91), (blockIndex 285), ByShape.mark91, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14144
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14176


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 286), ByShape.mark91, ByShape.mark286, ByShape.template173, [
      (EN.Certificate.SharedKeys.v14964,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 287), ByShape.mark91, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 288), ByShape.mark91, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 289), ByShape.mark91, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 290), ByShape.mark91, ByShape.mark290, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 291), ByShape.mark91, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 292), ByShape.mark91, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 293), ByShape.mark91, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 294), ByShape.mark91, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 91), (blockIndex 295), ByShape.mark91, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 296), ByShape.mark91, ByShape.mark296, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 297), ByShape.mark91, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 298), ByShape.mark91, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 299), ByShape.mark91, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 91), (blockIndex 300), ByShape.mark91, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 91), (blockIndex 301), ByShape.mark91, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 91), (blockIndex 302), ByShape.mark91, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 91), (blockIndex 303), ByShape.mark91, ByShape.mark303, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 304), ByShape.mark91, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 91), (blockIndex 305), ByShape.mark91, ByShape.mark305, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 306), ByShape.mark91, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 307), ByShape.mark91, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 308), ByShape.mark91, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 309), ByShape.mark91, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 310), ByShape.mark91, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 311), ByShape.mark91, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 312), ByShape.mark91, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 313), ByShape.mark91, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 314), ByShape.mark91, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 315), ByShape.mark91, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 91), (blockIndex 316), ByShape.mark91, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 317), ByShape.mark91, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14176
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14208


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 318), ByShape.mark91, ByShape.mark318, ByShape.template176, [
      (EN.Certificate.SharedKeys.v15146,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 319), ByShape.mark91, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 320), ByShape.mark91, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 321), ByShape.mark91, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 322), ByShape.mark91, ByShape.mark322, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 323), ByShape.mark91, ByShape.mark323, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 324), ByShape.mark91, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 325), ByShape.mark91, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 326), ByShape.mark91, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 91), (blockIndex 327), ByShape.mark91, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 328), ByShape.mark91, ByShape.mark328, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 329), ByShape.mark91, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 330), ByShape.mark91, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 331), ByShape.mark91, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 332), ByShape.mark91, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 333), ByShape.mark91, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 334), ByShape.mark91, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 335), ByShape.mark91, ByShape.mark335, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 336), ByShape.mark91, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 337), ByShape.mark91, ByShape.mark337, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 91), (blockIndex 338), ByShape.mark91, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 92), (blockIndex 92), ByShape.mark92, ByShape.mark92, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 92), (blockIndex 93), ByShape.mark92, ByShape.mark93, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 94), ByShape.mark92, ByShape.mark94, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 92), (blockIndex 95), ByShape.mark92, ByShape.mark95, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 96), ByShape.mark92, ByShape.mark96, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 92), (blockIndex 97), ByShape.mark92, ByShape.mark97, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 98), ByShape.mark92, ByShape.mark98, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 92), (blockIndex 99), ByShape.mark92, ByShape.mark99, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 100), ByShape.mark92, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 92), (blockIndex 101), ByShape.mark92, ByShape.mark101, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 102), ByShape.mark92, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14208
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14240


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 103), ByShape.mark92, ByShape.mark103, ByShape.template178, [
      (EN.Certificate.SharedKeys.v17804,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
      (EN.Certificate.SharedKeys.v32103,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 92), (blockIndex 104), ByShape.mark92, ByShape.mark104, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 105), ByShape.mark92, ByShape.mark105, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 106), ByShape.mark92, ByShape.mark106, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 107), ByShape.mark92, ByShape.mark107, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 108), ByShape.mark92, ByShape.mark108, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 109), ByShape.mark92, ByShape.mark109, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 110), ByShape.mark92, ByShape.mark110, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 111), ByShape.mark92, ByShape.mark111, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 112), ByShape.mark92, ByShape.mark112, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 92), (blockIndex 113), ByShape.mark92, ByShape.mark113, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 114), ByShape.mark92, ByShape.mark114, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 115), ByShape.mark92, ByShape.mark115, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 116), ByShape.mark92, ByShape.mark116, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 117), ByShape.mark92, ByShape.mark117, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 118), ByShape.mark92, ByShape.mark118, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 119), ByShape.mark92, ByShape.mark119, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 120), ByShape.mark92, ByShape.mark120, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 121), ByShape.mark92, ByShape.mark121, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 92), (blockIndex 122), ByShape.mark92, ByShape.mark122, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 123), ByShape.mark92, ByShape.mark123, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 124), ByShape.mark92, ByShape.mark124, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 125), ByShape.mark92, ByShape.mark125, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 126), ByShape.mark92, ByShape.mark126, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 127), ByShape.mark92, ByShape.mark127, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 128), ByShape.mark92, ByShape.mark128, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 129), ByShape.mark92, ByShape.mark129, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 130), ByShape.mark92, ByShape.mark130, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 131), ByShape.mark92, ByShape.mark131, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 92), (blockIndex 132), ByShape.mark92, ByShape.mark132, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 133), ByShape.mark92, ByShape.mark133, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 134), ByShape.mark92, ByShape.mark134, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14240
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14272


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 135), ByShape.mark92, ByShape.mark135, ByShape.template186, [
      (EN.Certificate.SharedKeys.v22792,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
      (EN.Certificate.SharedKeys.v38163,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 136), ByShape.mark92, ByShape.mark136, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 137), ByShape.mark92, ByShape.mark137, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 138), ByShape.mark92, ByShape.mark138, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 139), ByShape.mark92, ByShape.mark139, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 92), (blockIndex 140), ByShape.mark92, ByShape.mark140, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 92), (blockIndex 141), ByShape.mark92, ByShape.mark141, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 142), ByShape.mark92, ByShape.mark142, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 143), ByShape.mark92, ByShape.mark143, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 144), ByShape.mark92, ByShape.mark144, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 145), ByShape.mark92, ByShape.mark145, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 92), (blockIndex 146), ByShape.mark92, ByShape.mark146, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 147), ByShape.mark92, ByShape.mark147, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 148), ByShape.mark92, ByShape.mark148, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 149), ByShape.mark92, ByShape.mark149, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 92), (blockIndex 150), ByShape.mark92, ByShape.mark150, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 92), (blockIndex 151), ByShape.mark92, ByShape.mark151, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 152), ByShape.mark92, ByShape.mark152, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 153), ByShape.mark92, ByShape.mark153, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 154), ByShape.mark92, ByShape.mark154, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 155), ByShape.mark92, ByShape.mark155, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 92), (blockIndex 156), ByShape.mark92, ByShape.mark156, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 157), ByShape.mark92, ByShape.mark157, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 92), (blockIndex 158), ByShape.mark92, ByShape.mark158, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 159), ByShape.mark92, ByShape.mark159, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 92), (blockIndex 160), ByShape.mark92, ByShape.mark160, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 92), (blockIndex 161), ByShape.mark92, ByShape.mark161, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 162), ByShape.mark92, ByShape.mark162, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 163), ByShape.mark92, ByShape.mark163, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 164), ByShape.mark92, ByShape.mark164, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 165), ByShape.mark92, ByShape.mark165, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 166), ByShape.mark92, ByShape.mark166, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14272
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14304


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 167), ByShape.mark92, ByShape.mark167, ByShape.template189, [
      (EN.Certificate.SharedKeys.v30814,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
      (EN.Certificate.SharedKeys.v38779,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 168), ByShape.mark92, ByShape.mark168, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 92), (blockIndex 169), ByShape.mark92, ByShape.mark169, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 92), (blockIndex 170), ByShape.mark92, ByShape.mark170, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 92), (blockIndex 171), ByShape.mark92, ByShape.mark171, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 92), (blockIndex 172), ByShape.mark92, ByShape.mark172, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 173), ByShape.mark92, ByShape.mark173, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 174), ByShape.mark92, ByShape.mark174, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 175), ByShape.mark92, ByShape.mark175, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 176), ByShape.mark92, ByShape.mark176, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 177), ByShape.mark92, ByShape.mark177, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 178), ByShape.mark92, ByShape.mark178, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 179), ByShape.mark92, ByShape.mark179, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 180), ByShape.mark92, ByShape.mark180, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 181), ByShape.mark92, ByShape.mark181, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 182), ByShape.mark92, ByShape.mark182, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 183), ByShape.mark92, ByShape.mark183, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 184), ByShape.mark92, ByShape.mark184, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 92), (blockIndex 185), ByShape.mark92, ByShape.mark185, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 186), ByShape.mark92, ByShape.mark186, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 92), (blockIndex 187), ByShape.mark92, ByShape.mark187, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 188), ByShape.mark92, ByShape.mark188, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 189), ByShape.mark92, ByShape.mark189, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 92), (blockIndex 190), ByShape.mark92, ByShape.mark190, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 92), (blockIndex 191), ByShape.mark92, ByShape.mark191, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 192), ByShape.mark92, ByShape.mark192, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 193), ByShape.mark92, ByShape.mark193, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 194), ByShape.mark92, ByShape.mark194, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 92), (blockIndex 195), ByShape.mark92, ByShape.mark195, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 92), (blockIndex 196), ByShape.mark92, ByShape.mark196, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 197), ByShape.mark92, ByShape.mark197, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 198), ByShape.mark92, ByShape.mark198, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14304
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14336


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 199), ByShape.mark92, ByShape.mark199, ByShape.template193, [
      (EN.Certificate.SharedKeys.v26769,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
      (EN.Certificate.SharedKeys.v38906,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 200), ByShape.mark92, ByShape.mark200, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 201), ByShape.mark92, ByShape.mark201, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 92), (blockIndex 202), ByShape.mark92, ByShape.mark202, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 203), ByShape.mark92, ByShape.mark203, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 92), (blockIndex 204), ByShape.mark92, ByShape.mark204, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 205), ByShape.mark92, ByShape.mark205, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 206), ByShape.mark92, ByShape.mark206, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 207), ByShape.mark92, ByShape.mark207, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 208), ByShape.mark92, ByShape.mark208, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 209), ByShape.mark92, ByShape.mark209, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 210), ByShape.mark92, ByShape.mark210, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 211), ByShape.mark92, ByShape.mark211, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 212), ByShape.mark92, ByShape.mark212, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 213), ByShape.mark92, ByShape.mark213, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 214), ByShape.mark92, ByShape.mark214, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 92), (blockIndex 215), ByShape.mark92, ByShape.mark215, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 216), ByShape.mark92, ByShape.mark216, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 217), ByShape.mark92, ByShape.mark217, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 218), ByShape.mark92, ByShape.mark218, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 219), ByShape.mark92, ByShape.mark219, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 220), ByShape.mark92, ByShape.mark220, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 221), ByShape.mark92, ByShape.mark221, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 222), ByShape.mark92, ByShape.mark222, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 223), ByShape.mark92, ByShape.mark223, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 92), (blockIndex 224), ByShape.mark92, ByShape.mark224, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 225), ByShape.mark92, ByShape.mark225, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 226), ByShape.mark92, ByShape.mark226, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 227), ByShape.mark92, ByShape.mark227, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 228), ByShape.mark92, ByShape.mark228, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 229), ByShape.mark92, ByShape.mark229, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 230), ByShape.mark92, ByShape.mark230, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14336
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14368


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 231), ByShape.mark92, ByShape.mark231, ByShape.template196, [
      (EN.Certificate.SharedKeys.v34867,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
      (EN.Certificate.SharedKeys.v39320,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 232), ByShape.mark92, ByShape.mark232, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 233), ByShape.mark92, ByShape.mark233, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 92), (blockIndex 234), ByShape.mark92, ByShape.mark234, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 235), ByShape.mark92, ByShape.mark235, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 236), ByShape.mark92, ByShape.mark236, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 237), ByShape.mark92, ByShape.mark237, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 238), ByShape.mark92, ByShape.mark238, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 239), ByShape.mark92, ByShape.mark239, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 240), ByShape.mark92, ByShape.mark240, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 241), ByShape.mark92, ByShape.mark241, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 242), ByShape.mark92, ByShape.mark242, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 243), ByShape.mark92, ByShape.mark243, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 92), (blockIndex 244), ByShape.mark92, ByShape.mark244, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 245), ByShape.mark92, ByShape.mark245, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 246), ByShape.mark92, ByShape.mark246, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 247), ByShape.mark92, ByShape.mark247, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 248), ByShape.mark92, ByShape.mark248, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 249), ByShape.mark92, ByShape.mark249, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 250), ByShape.mark92, ByShape.mark250, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 251), ByShape.mark92, ByShape.mark251, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 252), ByShape.mark92, ByShape.mark252, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 253), ByShape.mark92, ByShape.mark253, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 254), ByShape.mark92, ByShape.mark254, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 92), (blockIndex 255), ByShape.mark92, ByShape.mark255, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 256), ByShape.mark92, ByShape.mark256, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 257), ByShape.mark92, ByShape.mark257, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 258), ByShape.mark92, ByShape.mark258, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 259), ByShape.mark92, ByShape.mark259, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 260), ByShape.mark92, ByShape.mark260, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 261), ByShape.mark92, ByShape.mark261, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 262), ByShape.mark92, ByShape.mark262, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14368
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1440


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 263), ByShape.mark7, ByShape.mark263, ByShape.template209, [
      (EN.Certificate.SharedKeys.v13589,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 7), (blockIndex 264), ByShape.mark7, ByShape.mark264, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), ByShape.mark7, ByShape.mark265, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), ByShape.mark7, ByShape.mark266, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 7), (blockIndex 267), ByShape.mark7, ByShape.mark267, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), ByShape.mark7, ByShape.mark268, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 7), (blockIndex 269), ByShape.mark7, ByShape.mark269, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 7), (blockIndex 270), ByShape.mark7, ByShape.mark270, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 271), ByShape.mark7, ByShape.mark271, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), ByShape.mark7, ByShape.mark272, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 7), (blockIndex 273), ByShape.mark7, ByShape.mark273, ByShape.template210, [
       (EN.Certificate.SharedKeys.v14633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), ByShape.mark7, ByShape.mark274, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), ByShape.mark7, ByShape.mark275, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), ByShape.mark7, ByShape.mark276, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 277), ByShape.mark7, ByShape.mark277, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), ByShape.mark7, ByShape.mark278, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 279), ByShape.mark7, ByShape.mark279, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 280), ByShape.mark7, ByShape.mark280, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), ByShape.mark7, ByShape.mark281, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), ByShape.mark7, ByShape.mark282, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 283), ByShape.mark7, ByShape.mark283, ByShape.template211, [
       (EN.Certificate.SharedKeys.v14719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 7), (blockIndex 284), ByShape.mark7, ByShape.mark284, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), ByShape.mark7, ByShape.mark285, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 286), ByShape.mark7, ByShape.mark286, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 287), ByShape.mark7, ByShape.mark287, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), ByShape.mark7, ByShape.mark288, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 289), ByShape.mark7, ByShape.mark289, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 290), ByShape.mark7, ByShape.mark290, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), ByShape.mark7, ByShape.mark291, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), ByShape.mark7, ByShape.mark292, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 293), ByShape.mark7, ByShape.mark293, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), ByShape.mark7, ByShape.mark294, ByShape.template212, [
       (EN.Certificate.SharedKeys.v14947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1440
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14400


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 263), ByShape.mark92, ByShape.mark263, ByShape.template199, [
      (EN.Certificate.SharedKeys.v23002,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
      (EN.Certificate.SharedKeys.v38329,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 92), (blockIndex 264), ByShape.mark92, ByShape.mark264, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 265), ByShape.mark92, ByShape.mark265, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 266), ByShape.mark92, ByShape.mark266, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 92), (blockIndex 267), ByShape.mark92, ByShape.mark267, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 92), (blockIndex 268), ByShape.mark92, ByShape.mark268, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 269), ByShape.mark92, ByShape.mark269, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 270), ByShape.mark92, ByShape.mark270, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 271), ByShape.mark92, ByShape.mark271, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 92), (blockIndex 272), ByShape.mark92, ByShape.mark272, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 273), ByShape.mark92, ByShape.mark273, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 92), (blockIndex 274), ByShape.mark92, ByShape.mark274, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 275), ByShape.mark92, ByShape.mark275, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 276), ByShape.mark92, ByShape.mark276, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 92), (blockIndex 277), ByShape.mark92, ByShape.mark277, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 278), ByShape.mark92, ByShape.mark278, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 279), ByShape.mark92, ByShape.mark279, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 92), (blockIndex 280), ByShape.mark92, ByShape.mark280, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 281), ByShape.mark92, ByShape.mark281, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 92), (blockIndex 282), ByShape.mark92, ByShape.mark282, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 283), ByShape.mark92, ByShape.mark283, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 92), (blockIndex 284), ByShape.mark92, ByShape.mark284, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 285), ByShape.mark92, ByShape.mark285, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 286), ByShape.mark92, ByShape.mark286, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 287), ByShape.mark92, ByShape.mark287, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 288), ByShape.mark92, ByShape.mark288, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 289), ByShape.mark92, ByShape.mark289, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 290), ByShape.mark92, ByShape.mark290, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 291), ByShape.mark92, ByShape.mark291, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 292), ByShape.mark92, ByShape.mark292, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 293), ByShape.mark92, ByShape.mark293, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 92), (blockIndex 294), ByShape.mark92, ByShape.mark294, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14400
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14432


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 295), ByShape.mark92, ByShape.mark295, ByShape.template203, [
      (EN.Certificate.SharedKeys.v30563,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
      (EN.Certificate.SharedKeys.v39253,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 296), ByShape.mark92, ByShape.mark296, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 297), ByShape.mark92, ByShape.mark297, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 298), ByShape.mark92, ByShape.mark298, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 299), ByShape.mark92, ByShape.mark299, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 300), ByShape.mark92, ByShape.mark300, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 301), ByShape.mark92, ByShape.mark301, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 302), ByShape.mark92, ByShape.mark302, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 303), ByShape.mark92, ByShape.mark303, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 304), ByShape.mark92, ByShape.mark304, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 92), (blockIndex 305), ByShape.mark92, ByShape.mark305, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 306), ByShape.mark92, ByShape.mark306, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 307), ByShape.mark92, ByShape.mark307, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 308), ByShape.mark92, ByShape.mark308, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 309), ByShape.mark92, ByShape.mark309, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 310), ByShape.mark92, ByShape.mark310, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 311), ByShape.mark92, ByShape.mark311, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 312), ByShape.mark92, ByShape.mark312, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 313), ByShape.mark92, ByShape.mark313, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 314), ByShape.mark92, ByShape.mark314, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 315), ByShape.mark92, ByShape.mark315, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 92), (blockIndex 316), ByShape.mark92, ByShape.mark316, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 317), ByShape.mark92, ByShape.mark317, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 318), ByShape.mark92, ByShape.mark318, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 319), ByShape.mark92, ByShape.mark319, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 320), ByShape.mark92, ByShape.mark320, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 321), ByShape.mark92, ByShape.mark321, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 322), ByShape.mark92, ByShape.mark322, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 323), ByShape.mark92, ByShape.mark323, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 324), ByShape.mark92, ByShape.mark324, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 325), ByShape.mark92, ByShape.mark325, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 92), (blockIndex 326), ByShape.mark92, ByShape.mark326, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14432
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14464


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 327), ByShape.mark92, ByShape.mark327, ByShape.template206, [
      (EN.Certificate.SharedKeys.v37959,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
      (EN.Certificate.SharedKeys.v39787,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 328), ByShape.mark92, ByShape.mark328, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 329), ByShape.mark92, ByShape.mark329, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 330), ByShape.mark92, ByShape.mark330, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 331), ByShape.mark92, ByShape.mark331, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 332), ByShape.mark92, ByShape.mark332, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 333), ByShape.mark92, ByShape.mark333, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 334), ByShape.mark92, ByShape.mark334, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 335), ByShape.mark92, ByShape.mark335, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 336), ByShape.mark92, ByShape.mark336, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 337), ByShape.mark92, ByShape.mark337, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 92), (blockIndex 338), ByShape.mark92, ByShape.mark338, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 93), (blockIndex 93), ByShape.mark93, ByShape.mark93, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 94), ByShape.mark93, ByShape.mark94, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 95), ByShape.mark93, ByShape.mark95, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 93), (blockIndex 96), ByShape.mark93, ByShape.mark96, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 97), ByShape.mark93, ByShape.mark97, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 98), ByShape.mark93, ByShape.mark98, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 99), ByShape.mark93, ByShape.mark99, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 100), ByShape.mark93, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 101), ByShape.mark93, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 102), ByShape.mark93, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 103), ByShape.mark93, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 93), (blockIndex 104), ByShape.mark93, ByShape.mark104, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 93), (blockIndex 105), ByShape.mark93, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 106), ByShape.mark93, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 107), ByShape.mark93, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 108), ByShape.mark93, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 109), ByShape.mark93, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 110), ByShape.mark93, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 111), ByShape.mark93, ByShape.mark111, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 93), (blockIndex 112), ByShape.mark93, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14464
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14496


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 113), ByShape.mark93, ByShape.mark113, ByShape.template155, [
      (EN.Certificate.SharedKeys.v10443,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 114), ByShape.mark93, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 115), ByShape.mark93, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 116), ByShape.mark93, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 117), ByShape.mark93, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 118), ByShape.mark93, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 119), ByShape.mark93, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 120), ByShape.mark93, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 121), ByShape.mark93, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 93), (blockIndex 122), ByShape.mark93, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 123), ByShape.mark93, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 124), ByShape.mark93, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 125), ByShape.mark93, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 126), ByShape.mark93, ByShape.mark126, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 93), (blockIndex 127), ByShape.mark93, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 128), ByShape.mark93, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 129), ByShape.mark93, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 93), (blockIndex 130), ByShape.mark93, ByShape.mark130, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 93), (blockIndex 131), ByShape.mark93, ByShape.mark131, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 93), (blockIndex 132), ByShape.mark93, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 133), ByShape.mark93, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 134), ByShape.mark93, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 135), ByShape.mark93, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 136), ByShape.mark93, ByShape.mark136, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 137), ByShape.mark93, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 138), ByShape.mark93, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 93), (blockIndex 139), ByShape.mark93, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 140), ByShape.mark93, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 93), (blockIndex 141), ByShape.mark93, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 142), ByShape.mark93, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 143), ByShape.mark93, ByShape.mark143, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 144), ByShape.mark93, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14496
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14528


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 145), ByShape.mark93, ByShape.mark145, ByShape.template158, [
      (EN.Certificate.SharedKeys.v13242,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 93), (blockIndex 146), ByShape.mark93, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 147), ByShape.mark93, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 148), ByShape.mark93, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 149), ByShape.mark93, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 150), ByShape.mark93, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 93), (blockIndex 151), ByShape.mark93, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 152), ByShape.mark93, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 153), ByShape.mark93, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 154), ByShape.mark93, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 155), ByShape.mark93, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 93), (blockIndex 156), ByShape.mark93, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 157), ByShape.mark93, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 158), ByShape.mark93, ByShape.mark158, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 159), ByShape.mark93, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 160), ByShape.mark93, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 93), (blockIndex 161), ByShape.mark93, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 162), ByShape.mark93, ByShape.mark162, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 163), ByShape.mark93, ByShape.mark163, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 164), ByShape.mark93, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 165), ByShape.mark93, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 93), (blockIndex 166), ByShape.mark93, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 167), ByShape.mark93, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 168), ByShape.mark93, ByShape.mark168, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 93), (blockIndex 169), ByShape.mark93, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 170), ByShape.mark93, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 93), (blockIndex 171), ByShape.mark93, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 93), (blockIndex 172), ByShape.mark93, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 173), ByShape.mark93, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 174), ByShape.mark93, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 93), (blockIndex 175), ByShape.mark93, ByShape.mark175, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 176), ByShape.mark93, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14528
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14560


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 177), ByShape.mark93, ByShape.mark177, ByShape.template162, [
      (EN.Certificate.SharedKeys.v08868,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 178), ByShape.mark93, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 93), (blockIndex 179), ByShape.mark93, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 180), ByShape.mark93, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 181), ByShape.mark93, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 182), ByShape.mark93, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 183), ByShape.mark93, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 184), ByShape.mark93, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 93), (blockIndex 185), ByShape.mark93, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 186), ByShape.mark93, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 93), (blockIndex 187), ByShape.mark93, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 188), ByShape.mark93, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 93), (blockIndex 189), ByShape.mark93, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 190), ByShape.mark93, ByShape.mark190, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 191), ByShape.mark93, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 93), (blockIndex 192), ByShape.mark93, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 193), ByShape.mark93, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 194), ByShape.mark93, ByShape.mark194, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 195), ByShape.mark93, ByShape.mark195, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 93), (blockIndex 196), ByShape.mark93, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 197), ByShape.mark93, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 198), ByShape.mark93, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 199), ByShape.mark93, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 200), ByShape.mark93, ByShape.mark200, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 93), (blockIndex 201), ByShape.mark93, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 93), (blockIndex 202), ByShape.mark93, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 203), ByShape.mark93, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 204), ByShape.mark93, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 93), (blockIndex 205), ByShape.mark93, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 206), ByShape.mark93, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 207), ByShape.mark93, ByShape.mark207, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 208), ByShape.mark93, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14560
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14592


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 209), ByShape.mark93, ByShape.mark209, ByShape.template165, [
      (EN.Certificate.SharedKeys.v13247,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 93), (blockIndex 210), ByShape.mark93, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 211), ByShape.mark93, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 212), ByShape.mark93, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 93), (blockIndex 213), ByShape.mark93, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 214), ByShape.mark93, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 93), (blockIndex 215), ByShape.mark93, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 216), ByShape.mark93, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 217), ByShape.mark93, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 218), ByShape.mark93, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 219), ByShape.mark93, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 220), ByShape.mark93, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 221), ByShape.mark93, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 222), ByShape.mark93, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 223), ByShape.mark93, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 93), (blockIndex 224), ByShape.mark93, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 225), ByShape.mark93, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 226), ByShape.mark93, ByShape.mark226, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 227), ByShape.mark93, ByShape.mark227, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 228), ByShape.mark93, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 93), (blockIndex 229), ByShape.mark93, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 230), ByShape.mark93, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 231), ByShape.mark93, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 93), (blockIndex 232), ByShape.mark93, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 93), (blockIndex 233), ByShape.mark93, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 93), (blockIndex 234), ByShape.mark93, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 235), ByShape.mark93, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 236), ByShape.mark93, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 237), ByShape.mark93, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 238), ByShape.mark93, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 93), (blockIndex 239), ByShape.mark93, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 240), ByShape.mark93, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14592
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14624


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 241), ByShape.mark93, ByShape.mark241, ByShape.template168, [
      (EN.Certificate.SharedKeys.v13777,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 242), ByShape.mark93, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 93), (blockIndex 243), ByShape.mark93, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 93), (blockIndex 244), ByShape.mark93, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 245), ByShape.mark93, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 246), ByShape.mark93, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 247), ByShape.mark93, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 248), ByShape.mark93, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 93), (blockIndex 249), ByShape.mark93, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 250), ByShape.mark93, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 251), ByShape.mark93, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 252), ByShape.mark93, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 93), (blockIndex 253), ByShape.mark93, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 93), (blockIndex 254), ByShape.mark93, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 93), (blockIndex 255), ByShape.mark93, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 256), ByShape.mark93, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 257), ByShape.mark93, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 258), ByShape.mark93, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 93), (blockIndex 259), ByShape.mark93, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 260), ByShape.mark93, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 261), ByShape.mark93, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 262), ByShape.mark93, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 263), ByShape.mark93, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 93), (blockIndex 264), ByShape.mark93, ByShape.mark264, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 93), (blockIndex 265), ByShape.mark93, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 93), (blockIndex 266), ByShape.mark93, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 93), (blockIndex 267), ByShape.mark93, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 93), (blockIndex 268), ByShape.mark93, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 93), (blockIndex 269), ByShape.mark93, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 93), (blockIndex 270), ByShape.mark93, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 93), (blockIndex 271), ByShape.mark93, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 93), (blockIndex 272), ByShape.mark93, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14624
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14656


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 273), ByShape.mark93, ByShape.mark273, ByShape.template171, [
      (EN.Certificate.SharedKeys.v14632,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 93), (blockIndex 274), ByShape.mark93, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 275), ByShape.mark93, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 276), ByShape.mark93, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 277), ByShape.mark93, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 278), ByShape.mark93, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 279), ByShape.mark93, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 280), ByShape.mark93, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 281), ByShape.mark93, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 282), ByShape.mark93, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 283), ByShape.mark93, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 93), (blockIndex 284), ByShape.mark93, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 285), ByShape.mark93, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 93), (blockIndex 286), ByShape.mark93, ByShape.mark286, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 287), ByShape.mark93, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 288), ByShape.mark93, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 93), (blockIndex 289), ByShape.mark93, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 290), ByShape.mark93, ByShape.mark290, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 291), ByShape.mark93, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 292), ByShape.mark93, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 293), ByShape.mark93, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 294), ByShape.mark93, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 93), (blockIndex 295), ByShape.mark93, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 296), ByShape.mark93, ByShape.mark296, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 297), ByShape.mark93, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 298), ByShape.mark93, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 299), ByShape.mark93, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 300), ByShape.mark93, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 301), ByShape.mark93, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 93), (blockIndex 302), ByShape.mark93, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 93), (blockIndex 303), ByShape.mark93, ByShape.mark303, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 93), (blockIndex 304), ByShape.mark93, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14656
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0024 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14688


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 305), ByShape.mark93, ByShape.mark305, ByShape.template175, [
      (EN.Certificate.SharedKeys.v14968,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 93), (blockIndex 306), ByShape.mark93, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 307), ByShape.mark93, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 308), ByShape.mark93, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 309), ByShape.mark93, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 93), (blockIndex 310), ByShape.mark93, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 311), ByShape.mark93, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 312), ByShape.mark93, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 313), ByShape.mark93, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 93), (blockIndex 314), ByShape.mark93, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 93), (blockIndex 315), ByShape.mark93, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 93), (blockIndex 316), ByShape.mark93, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 317), ByShape.mark93, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 93), (blockIndex 318), ByShape.mark93, ByShape.mark318, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 319), ByShape.mark93, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 93), (blockIndex 320), ByShape.mark93, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 321), ByShape.mark93, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 322), ByShape.mark93, ByShape.mark322, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 93), (blockIndex 323), ByShape.mark93, ByShape.mark323, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 324), ByShape.mark93, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 93), (blockIndex 325), ByShape.mark93, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 93), (blockIndex 326), ByShape.mark93, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 93), (blockIndex 327), ByShape.mark93, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 328), ByShape.mark93, ByShape.mark328, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 93), (blockIndex 329), ByShape.mark93, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 330), ByShape.mark93, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 93), (blockIndex 331), ByShape.mark93, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 332), ByShape.mark93, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 333), ByShape.mark93, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 334), ByShape.mark93, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 93), (blockIndex 335), ByShape.mark93, ByShape.mark335, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 336), ByShape.mark93, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14688
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1472


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 295), ByShape.mark7, ByShape.mark295, ByShape.template213, [
      (EN.Certificate.SharedKeys.v14786,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), ByShape.mark7, ByShape.mark296, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 297), ByShape.mark7, ByShape.mark297, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), ByShape.mark7, ByShape.mark298, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), ByShape.mark7, ByShape.mark299, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 300), ByShape.mark7, ByShape.mark300, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), ByShape.mark7, ByShape.mark301, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 302), ByShape.mark7, ByShape.mark302, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 303), ByShape.mark7, ByShape.mark303, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 304), ByShape.mark7, ByShape.mark304, ByShape.template213, [
       (EN.Certificate.SharedKeys.v14811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 7), (blockIndex 305), ByShape.mark7, ByShape.mark305, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 306), ByShape.mark7, ByShape.mark306, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 7), (blockIndex 307), ByShape.mark7, ByShape.mark307, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 308), ByShape.mark7, ByShape.mark308, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 7), (blockIndex 309), ByShape.mark7, ByShape.mark309, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 310), ByShape.mark7, ByShape.mark310, ByShape.template214, [
       (EN.Certificate.SharedKeys.v15001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 311), ByShape.mark7, ByShape.mark311, ByShape.template214, [
       (EN.Certificate.SharedKeys.v15015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 312), ByShape.mark7, ByShape.mark312, ByShape.template214, [
       (EN.Certificate.SharedKeys.v15008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 313), ByShape.mark7, ByShape.mark313, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 314), ByShape.mark7, ByShape.mark314, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 315), ByShape.mark7, ByShape.mark315, ByShape.template214, [
       (EN.Certificate.SharedKeys.v14987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 7), (blockIndex 316), ByShape.mark7, ByShape.mark316, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 317), ByShape.mark7, ByShape.mark317, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 318), ByShape.mark7, ByShape.mark318, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 319), ByShape.mark7, ByShape.mark319, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 320), ByShape.mark7, ByShape.mark320, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 321), ByShape.mark7, ByShape.mark321, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 322), ByShape.mark7, ByShape.mark322, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 7), (blockIndex 323), ByShape.mark7, ByShape.mark323, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 324), ByShape.mark7, ByShape.mark324, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 7), (blockIndex 325), ByShape.mark7, ByShape.mark325, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 7), (blockIndex 326), ByShape.mark7, ByShape.mark326, ByShape.template215, [
       (EN.Certificate.SharedKeys.v15175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14720


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 337), ByShape.mark93, ByShape.mark337, ByShape.template177, [
      (EN.Certificate.SharedKeys.v15373,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 93), (blockIndex 338), ByShape.mark93, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 94), (blockIndex 94), ByShape.mark94, ByShape.mark94, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 94), (blockIndex 95), ByShape.mark94, ByShape.mark95, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 96), ByShape.mark94, ByShape.mark96, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 94), (blockIndex 97), ByShape.mark94, ByShape.mark97, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 98), ByShape.mark94, ByShape.mark98, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 94), (blockIndex 99), ByShape.mark94, ByShape.mark99, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 100), ByShape.mark94, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 94), (blockIndex 101), ByShape.mark94, ByShape.mark101, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 102), ByShape.mark94, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 94), (blockIndex 103), ByShape.mark94, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 94), (blockIndex 104), ByShape.mark94, ByShape.mark104, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 105), ByShape.mark94, ByShape.mark105, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 106), ByShape.mark94, ByShape.mark106, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 107), ByShape.mark94, ByShape.mark107, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 108), ByShape.mark94, ByShape.mark108, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 109), ByShape.mark94, ByShape.mark109, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 110), ByShape.mark94, ByShape.mark110, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 111), ByShape.mark94, ByShape.mark111, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 112), ByShape.mark94, ByShape.mark112, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 94), (blockIndex 113), ByShape.mark94, ByShape.mark113, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 114), ByShape.mark94, ByShape.mark114, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 115), ByShape.mark94, ByShape.mark115, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 116), ByShape.mark94, ByShape.mark116, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 117), ByShape.mark94, ByShape.mark117, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 118), ByShape.mark94, ByShape.mark118, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 119), ByShape.mark94, ByShape.mark119, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 120), ByShape.mark94, ByShape.mark120, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 121), ByShape.mark94, ByShape.mark121, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 94), (blockIndex 122), ByShape.mark94, ByShape.mark122, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 123), ByShape.mark94, ByShape.mark123, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14720
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14752


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 124), ByShape.mark94, ByShape.mark124, ByShape.template185, [
      (EN.Certificate.SharedKeys.v20953,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
      (EN.Certificate.SharedKeys.v33239,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 125), ByShape.mark94, ByShape.mark125, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 126), ByShape.mark94, ByShape.mark126, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 127), ByShape.mark94, ByShape.mark127, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 128), ByShape.mark94, ByShape.mark128, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 129), ByShape.mark94, ByShape.mark129, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 130), ByShape.mark94, ByShape.mark130, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 131), ByShape.mark94, ByShape.mark131, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 94), (blockIndex 132), ByShape.mark94, ByShape.mark132, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 133), ByShape.mark94, ByShape.mark133, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 134), ByShape.mark94, ByShape.mark134, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 135), ByShape.mark94, ByShape.mark135, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 136), ByShape.mark94, ByShape.mark136, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 137), ByShape.mark94, ByShape.mark137, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 94), (blockIndex 138), ByShape.mark94, ByShape.mark138, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 94), (blockIndex 139), ByShape.mark94, ByShape.mark139, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 94), (blockIndex 140), ByShape.mark94, ByShape.mark140, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 94), (blockIndex 141), ByShape.mark94, ByShape.mark141, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 142), ByShape.mark94, ByShape.mark142, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 143), ByShape.mark94, ByShape.mark143, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 144), ByShape.mark94, ByShape.mark144, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 145), ByShape.mark94, ByShape.mark145, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 146), ByShape.mark94, ByShape.mark146, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 147), ByShape.mark94, ByShape.mark147, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 148), ByShape.mark94, ByShape.mark148, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 149), ByShape.mark94, ByShape.mark149, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 150), ByShape.mark94, ByShape.mark150, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 94), (blockIndex 151), ByShape.mark94, ByShape.mark151, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 94), (blockIndex 152), ByShape.mark94, ByShape.mark152, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 94), (blockIndex 153), ByShape.mark94, ByShape.mark153, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 94), (blockIndex 154), ByShape.mark94, ByShape.mark154, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 94), (blockIndex 155), ByShape.mark94, ByShape.mark155, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14752
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14784


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 156), ByShape.mark94, ByShape.mark156, ByShape.template188, [
      (EN.Certificate.SharedKeys.v26846,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
      (EN.Certificate.SharedKeys.v38734,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 94), (blockIndex 157), ByShape.mark94, ByShape.mark157, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 94), (blockIndex 158), ByShape.mark94, ByShape.mark158, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 94), (blockIndex 159), ByShape.mark94, ByShape.mark159, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 94), (blockIndex 160), ByShape.mark94, ByShape.mark160, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 94), (blockIndex 161), ByShape.mark94, ByShape.mark161, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 162), ByShape.mark94, ByShape.mark162, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 163), ByShape.mark94, ByShape.mark163, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 164), ByShape.mark94, ByShape.mark164, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 165), ByShape.mark94, ByShape.mark165, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 166), ByShape.mark94, ByShape.mark166, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 167), ByShape.mark94, ByShape.mark167, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 168), ByShape.mark94, ByShape.mark168, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 94), (blockIndex 169), ByShape.mark94, ByShape.mark169, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 170), ByShape.mark94, ByShape.mark170, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 94), (blockIndex 171), ByShape.mark94, ByShape.mark171, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 94), (blockIndex 172), ByShape.mark94, ByShape.mark172, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 173), ByShape.mark94, ByShape.mark173, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 174), ByShape.mark94, ByShape.mark174, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 175), ByShape.mark94, ByShape.mark175, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 176), ByShape.mark94, ByShape.mark176, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 177), ByShape.mark94, ByShape.mark177, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 178), ByShape.mark94, ByShape.mark178, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 179), ByShape.mark94, ByShape.mark179, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 94), (blockIndex 180), ByShape.mark94, ByShape.mark180, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 181), ByShape.mark94, ByShape.mark181, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 182), ByShape.mark94, ByShape.mark182, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 183), ByShape.mark94, ByShape.mark183, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 184), ByShape.mark94, ByShape.mark184, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 94), (blockIndex 185), ByShape.mark94, ByShape.mark185, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 186), ByShape.mark94, ByShape.mark186, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 187), ByShape.mark94, ByShape.mark187, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14784
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14816


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 188), ByShape.mark94, ByShape.mark188, ByShape.template192, [
      (EN.Certificate.SharedKeys.v26547,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
      (EN.Certificate.SharedKeys.v38804,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 189), ByShape.mark94, ByShape.mark189, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 190), ByShape.mark94, ByShape.mark190, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 191), ByShape.mark94, ByShape.mark191, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 192), ByShape.mark94, ByShape.mark192, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 193), ByShape.mark94, ByShape.mark193, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 194), ByShape.mark94, ByShape.mark194, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 195), ByShape.mark94, ByShape.mark195, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 94), (blockIndex 196), ByShape.mark94, ByShape.mark196, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 197), ByShape.mark94, ByShape.mark197, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 198), ByShape.mark94, ByShape.mark198, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 199), ByShape.mark94, ByShape.mark199, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 200), ByShape.mark94, ByShape.mark200, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 201), ByShape.mark94, ByShape.mark201, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 202), ByShape.mark94, ByShape.mark202, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 203), ByShape.mark94, ByShape.mark203, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 204), ByShape.mark94, ByShape.mark204, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 94), (blockIndex 205), ByShape.mark94, ByShape.mark205, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 206), ByShape.mark94, ByShape.mark206, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 207), ByShape.mark94, ByShape.mark207, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 208), ByShape.mark94, ByShape.mark208, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 209), ByShape.mark94, ByShape.mark209, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 210), ByShape.mark94, ByShape.mark210, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 211), ByShape.mark94, ByShape.mark211, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 212), ByShape.mark94, ByShape.mark212, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 213), ByShape.mark94, ByShape.mark213, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 214), ByShape.mark94, ByShape.mark214, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 94), (blockIndex 215), ByShape.mark94, ByShape.mark215, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 216), ByShape.mark94, ByShape.mark216, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 217), ByShape.mark94, ByShape.mark217, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 218), ByShape.mark94, ByShape.mark218, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 219), ByShape.mark94, ByShape.mark219, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14816
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14848


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 220), ByShape.mark94, ByShape.mark220, ByShape.template195, [
      (EN.Certificate.SharedKeys.v28177,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
      (EN.Certificate.SharedKeys.v39160,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 221), ByShape.mark94, ByShape.mark221, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 222), ByShape.mark94, ByShape.mark222, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 223), ByShape.mark94, ByShape.mark223, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 94), (blockIndex 224), ByShape.mark94, ByShape.mark224, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 225), ByShape.mark94, ByShape.mark225, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 226), ByShape.mark94, ByShape.mark226, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 227), ByShape.mark94, ByShape.mark227, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 228), ByShape.mark94, ByShape.mark228, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 229), ByShape.mark94, ByShape.mark229, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 230), ByShape.mark94, ByShape.mark230, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 231), ByShape.mark94, ByShape.mark231, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 232), ByShape.mark94, ByShape.mark232, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 233), ByShape.mark94, ByShape.mark233, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 94), (blockIndex 234), ByShape.mark94, ByShape.mark234, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 235), ByShape.mark94, ByShape.mark235, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 236), ByShape.mark94, ByShape.mark236, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 237), ByShape.mark94, ByShape.mark237, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 238), ByShape.mark94, ByShape.mark238, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 239), ByShape.mark94, ByShape.mark239, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 240), ByShape.mark94, ByShape.mark240, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 241), ByShape.mark94, ByShape.mark241, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 242), ByShape.mark94, ByShape.mark242, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 243), ByShape.mark94, ByShape.mark243, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 94), (blockIndex 244), ByShape.mark94, ByShape.mark244, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 245), ByShape.mark94, ByShape.mark245, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 246), ByShape.mark94, ByShape.mark246, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 247), ByShape.mark94, ByShape.mark247, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 248), ByShape.mark94, ByShape.mark248, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 249), ByShape.mark94, ByShape.mark249, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 250), ByShape.mark94, ByShape.mark250, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 251), ByShape.mark94, ByShape.mark251, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14848
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14880


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 252), ByShape.mark94, ByShape.mark252, ByShape.template198, [
      (EN.Certificate.SharedKeys.v37874,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
      (EN.Certificate.SharedKeys.v39661,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 253), ByShape.mark94, ByShape.mark253, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 254), ByShape.mark94, ByShape.mark254, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 94), (blockIndex 255), ByShape.mark94, ByShape.mark255, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 256), ByShape.mark94, ByShape.mark256, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 257), ByShape.mark94, ByShape.mark257, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 258), ByShape.mark94, ByShape.mark258, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 259), ByShape.mark94, ByShape.mark259, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 260), ByShape.mark94, ByShape.mark260, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 261), ByShape.mark94, ByShape.mark261, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 262), ByShape.mark94, ByShape.mark262, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 263), ByShape.mark94, ByShape.mark263, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 94), (blockIndex 264), ByShape.mark94, ByShape.mark264, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 265), ByShape.mark94, ByShape.mark265, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 266), ByShape.mark94, ByShape.mark266, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 267), ByShape.mark94, ByShape.mark267, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 268), ByShape.mark94, ByShape.mark268, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 269), ByShape.mark94, ByShape.mark269, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 270), ByShape.mark94, ByShape.mark270, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 271), ByShape.mark94, ByShape.mark271, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 272), ByShape.mark94, ByShape.mark272, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 273), ByShape.mark94, ByShape.mark273, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 94), (blockIndex 274), ByShape.mark94, ByShape.mark274, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 275), ByShape.mark94, ByShape.mark275, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 276), ByShape.mark94, ByShape.mark276, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 277), ByShape.mark94, ByShape.mark277, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 278), ByShape.mark94, ByShape.mark278, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 279), ByShape.mark94, ByShape.mark279, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 280), ByShape.mark94, ByShape.mark280, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 281), ByShape.mark94, ByShape.mark281, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 282), ByShape.mark94, ByShape.mark282, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 94), (blockIndex 283), ByShape.mark94, ByShape.mark283, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14880
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14912


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 284), ByShape.mark94, ByShape.mark284, ByShape.template202, [
      (EN.Certificate.SharedKeys.v31021,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
      (EN.Certificate.SharedKeys.v39090,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 285), ByShape.mark94, ByShape.mark285, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 286), ByShape.mark94, ByShape.mark286, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 287), ByShape.mark94, ByShape.mark287, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 288), ByShape.mark94, ByShape.mark288, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 289), ByShape.mark94, ByShape.mark289, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 290), ByShape.mark94, ByShape.mark290, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 291), ByShape.mark94, ByShape.mark291, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 292), ByShape.mark94, ByShape.mark292, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 293), ByShape.mark94, ByShape.mark293, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 294), ByShape.mark94, ByShape.mark294, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 94), (blockIndex 295), ByShape.mark94, ByShape.mark295, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 296), ByShape.mark94, ByShape.mark296, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 297), ByShape.mark94, ByShape.mark297, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 298), ByShape.mark94, ByShape.mark298, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 299), ByShape.mark94, ByShape.mark299, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 300), ByShape.mark94, ByShape.mark300, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 301), ByShape.mark94, ByShape.mark301, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 302), ByShape.mark94, ByShape.mark302, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 303), ByShape.mark94, ByShape.mark303, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 304), ByShape.mark94, ByShape.mark304, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 94), (blockIndex 305), ByShape.mark94, ByShape.mark305, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 306), ByShape.mark94, ByShape.mark306, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 307), ByShape.mark94, ByShape.mark307, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 308), ByShape.mark94, ByShape.mark308, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 309), ByShape.mark94, ByShape.mark309, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 310), ByShape.mark94, ByShape.mark310, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 311), ByShape.mark94, ByShape.mark311, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 312), ByShape.mark94, ByShape.mark312, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 313), ByShape.mark94, ByShape.mark313, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 314), ByShape.mark94, ByShape.mark314, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 94), (blockIndex 315), ByShape.mark94, ByShape.mark315, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14912
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14944


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 316), ByShape.mark94, ByShape.mark316, ByShape.template205, [
      (EN.Certificate.SharedKeys.v36867,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
      (EN.Certificate.SharedKeys.v39572,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 317), ByShape.mark94, ByShape.mark317, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 318), ByShape.mark94, ByShape.mark318, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 319), ByShape.mark94, ByShape.mark319, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 320), ByShape.mark94, ByShape.mark320, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 321), ByShape.mark94, ByShape.mark321, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 322), ByShape.mark94, ByShape.mark322, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 323), ByShape.mark94, ByShape.mark323, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 324), ByShape.mark94, ByShape.mark324, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 325), ByShape.mark94, ByShape.mark325, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 326), ByShape.mark94, ByShape.mark326, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 94), (blockIndex 327), ByShape.mark94, ByShape.mark327, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 328), ByShape.mark94, ByShape.mark328, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 329), ByShape.mark94, ByShape.mark329, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 330), ByShape.mark94, ByShape.mark330, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 331), ByShape.mark94, ByShape.mark331, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 332), ByShape.mark94, ByShape.mark332, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 333), ByShape.mark94, ByShape.mark333, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 334), ByShape.mark94, ByShape.mark334, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 335), ByShape.mark94, ByShape.mark335, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 336), ByShape.mark94, ByShape.mark336, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 337), ByShape.mark94, ByShape.mark337, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 94), (blockIndex 338), ByShape.mark94, ByShape.mark338, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 95), (blockIndex 95), ByShape.mark95, ByShape.mark95, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 96), ByShape.mark95, ByShape.mark96, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 95), (blockIndex 97), ByShape.mark95, ByShape.mark97, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 98), ByShape.mark95, ByShape.mark98, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 95), (blockIndex 99), ByShape.mark95, ByShape.mark99, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 100), ByShape.mark95, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 95), (blockIndex 101), ByShape.mark95, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v02981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 102), ByShape.mark95, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 95), (blockIndex 103), ByShape.mark95, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14944
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives14976


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 104), ByShape.mark95, ByShape.mark104, ByShape.template154, [
      (EN.Certificate.SharedKeys.v10081,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 95), (blockIndex 105), ByShape.mark95, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 106), ByShape.mark95, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 107), ByShape.mark95, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 108), ByShape.mark95, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 95), (blockIndex 109), ByShape.mark95, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 110), ByShape.mark95, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 111), ByShape.mark95, ByShape.mark111, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 112), ByShape.mark95, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 95), (blockIndex 113), ByShape.mark95, ByShape.mark113, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 114), ByShape.mark95, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 115), ByShape.mark95, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 116), ByShape.mark95, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 117), ByShape.mark95, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 118), ByShape.mark95, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 119), ByShape.mark95, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 120), ByShape.mark95, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 121), ByShape.mark95, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 95), (blockIndex 122), ByShape.mark95, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 123), ByShape.mark95, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 124), ByShape.mark95, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 125), ByShape.mark95, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 126), ByShape.mark95, ByShape.mark126, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 95), (blockIndex 127), ByShape.mark95, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 128), ByShape.mark95, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 129), ByShape.mark95, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 95), (blockIndex 130), ByShape.mark95, ByShape.mark130, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 95), (blockIndex 131), ByShape.mark95, ByShape.mark131, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 95), (blockIndex 132), ByShape.mark95, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 133), ByShape.mark95, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 134), ByShape.mark95, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 135), ByShape.mark95, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives14976
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15008


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 136), ByShape.mark95, ByShape.mark136, ByShape.template157, [
      (EN.Certificate.SharedKeys.v12701,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 95), (blockIndex 137), ByShape.mark95, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 138), ByShape.mark95, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 95), (blockIndex 139), ByShape.mark95, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 140), ByShape.mark95, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 95), (blockIndex 141), ByShape.mark95, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 142), ByShape.mark95, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 143), ByShape.mark95, ByShape.mark143, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 95), (blockIndex 144), ByShape.mark95, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 145), ByShape.mark95, ByShape.mark145, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 146), ByShape.mark95, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 147), ByShape.mark95, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 148), ByShape.mark95, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 95), (blockIndex 149), ByShape.mark95, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 150), ByShape.mark95, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 95), (blockIndex 151), ByShape.mark95, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 152), ByShape.mark95, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 153), ByShape.mark95, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 154), ByShape.mark95, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 155), ByShape.mark95, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 95), (blockIndex 156), ByShape.mark95, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 157), ByShape.mark95, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 95), (blockIndex 158), ByShape.mark95, ByShape.mark158, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 159), ByShape.mark95, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 160), ByShape.mark95, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 95), (blockIndex 161), ByShape.mark95, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 162), ByShape.mark95, ByShape.mark162, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 163), ByShape.mark95, ByShape.mark163, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 164), ByShape.mark95, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 165), ByShape.mark95, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 95), (blockIndex 166), ByShape.mark95, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 167), ByShape.mark95, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15008
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1504


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 327), ByShape.mark7, ByShape.mark327, ByShape.template216, [
      (EN.Certificate.SharedKeys.v15294,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 328), ByShape.mark7, ByShape.mark328, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 329), ByShape.mark7, ByShape.mark329, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 330), ByShape.mark7, ByShape.mark330, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 331), ByShape.mark7, ByShape.mark331, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 332), ByShape.mark7, ByShape.mark332, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 333), ByShape.mark7, ByShape.mark333, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 334), ByShape.mark7, ByShape.mark334, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 7), (blockIndex 335), ByShape.mark7, ByShape.mark335, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 336), ByShape.mark7, ByShape.mark336, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 7), (blockIndex 337), ByShape.mark7, ByShape.mark337, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 7), (blockIndex 338), ByShape.mark7, ByShape.mark338, ByShape.template216, [
       (EN.Certificate.SharedKeys.v15337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 8), (blockIndex 8), ByShape.mark8, ByShape.mark8, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 9), ByShape.mark8, ByShape.mark9, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 10), ByShape.mark8, ByShape.mark10, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 11), ByShape.mark8, ByShape.mark11, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 12), ByShape.mark8, ByShape.mark12, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 13), ByShape.mark8, ByShape.mark13, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 14), ByShape.mark8, ByShape.mark14, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 15), ByShape.mark8, ByShape.mark15, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 8), (blockIndex 16), ByShape.mark8, ByShape.mark16, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 17), ByShape.mark8, ByShape.mark17, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 18), ByShape.mark8, ByShape.mark18, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 19), ByShape.mark8, ByShape.mark19, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 20), ByShape.mark8, ByShape.mark20, ByShape.template218, [
       (EN.Certificate.SharedKeys.v05739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 21), ByShape.mark8, ByShape.mark21, ByShape.template217, [
       (EN.Certificate.SharedKeys.v16383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 22), ByShape.mark8, ByShape.mark22, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 23), ByShape.mark8, ByShape.mark23, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 24), ByShape.mark8, ByShape.mark24, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 25), ByShape.mark8, ByShape.mark25, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 26), ByShape.mark8, ByShape.mark26, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 27), ByShape.mark8, ByShape.mark27, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1504
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15040


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 168), ByShape.mark95, ByShape.mark168, ByShape.template160, [
      (EN.Certificate.SharedKeys.v14217,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 95), (blockIndex 169), ByShape.mark95, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 170), ByShape.mark95, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 95), (blockIndex 171), ByShape.mark95, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 95), (blockIndex 172), ByShape.mark95, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 95), (blockIndex 173), ByShape.mark95, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 174), ByShape.mark95, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 175), ByShape.mark95, ByShape.mark175, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 176), ByShape.mark95, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 177), ByShape.mark95, ByShape.mark177, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 178), ByShape.mark95, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 179), ByShape.mark95, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 180), ByShape.mark95, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 181), ByShape.mark95, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 182), ByShape.mark95, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 183), ByShape.mark95, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 184), ByShape.mark95, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 95), (blockIndex 185), ByShape.mark95, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 186), ByShape.mark95, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 95), (blockIndex 187), ByShape.mark95, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 188), ByShape.mark95, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 95), (blockIndex 189), ByShape.mark95, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 190), ByShape.mark95, ByShape.mark190, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 191), ByShape.mark95, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 192), ByShape.mark95, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 193), ByShape.mark95, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 194), ByShape.mark95, ByShape.mark194, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 195), ByShape.mark95, ByShape.mark195, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 95), (blockIndex 196), ByShape.mark95, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 197), ByShape.mark95, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 198), ByShape.mark95, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 199), ByShape.mark95, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15040
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15072


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 200), ByShape.mark95, ByShape.mark200, ByShape.template164, [
      (EN.Certificate.SharedKeys.v12686,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 201), ByShape.mark95, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 95), (blockIndex 202), ByShape.mark95, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 203), ByShape.mark95, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 204), ByShape.mark95, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 95), (blockIndex 205), ByShape.mark95, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 206), ByShape.mark95, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 207), ByShape.mark95, ByShape.mark207, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 208), ByShape.mark95, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 209), ByShape.mark95, ByShape.mark209, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 210), ByShape.mark95, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 211), ByShape.mark95, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 212), ByShape.mark95, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 213), ByShape.mark95, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 214), ByShape.mark95, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 95), (blockIndex 215), ByShape.mark95, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 216), ByShape.mark95, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 217), ByShape.mark95, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 218), ByShape.mark95, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 219), ByShape.mark95, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 220), ByShape.mark95, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 221), ByShape.mark95, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 222), ByShape.mark95, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 223), ByShape.mark95, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 95), (blockIndex 224), ByShape.mark95, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 225), ByShape.mark95, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 226), ByShape.mark95, ByShape.mark226, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 227), ByShape.mark95, ByShape.mark227, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 228), ByShape.mark95, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 95), (blockIndex 229), ByShape.mark95, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 230), ByShape.mark95, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 95), (blockIndex 231), ByShape.mark95, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15072
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15104


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 232), ByShape.mark95, ByShape.mark232, ByShape.template167, [
      (EN.Certificate.SharedKeys.v11321,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 95), (blockIndex 233), ByShape.mark95, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 95), (blockIndex 234), ByShape.mark95, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 235), ByShape.mark95, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 236), ByShape.mark95, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 237), ByShape.mark95, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 238), ByShape.mark95, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 95), (blockIndex 239), ByShape.mark95, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 240), ByShape.mark95, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 241), ByShape.mark95, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 242), ByShape.mark95, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 243), ByShape.mark95, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 95), (blockIndex 244), ByShape.mark95, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 245), ByShape.mark95, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 246), ByShape.mark95, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 247), ByShape.mark95, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 248), ByShape.mark95, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 95), (blockIndex 249), ByShape.mark95, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 250), ByShape.mark95, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 251), ByShape.mark95, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 252), ByShape.mark95, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 95), (blockIndex 253), ByShape.mark95, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 95), (blockIndex 254), ByShape.mark95, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 95), (blockIndex 255), ByShape.mark95, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 256), ByShape.mark95, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 257), ByShape.mark95, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 258), ByShape.mark95, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 259), ByShape.mark95, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 260), ByShape.mark95, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 261), ByShape.mark95, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 262), ByShape.mark95, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 95), (blockIndex 263), ByShape.mark95, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15104
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15136


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 264), ByShape.mark95, ByShape.mark264, ByShape.template171, [
      (EN.Certificate.SharedKeys.v14613,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 95), (blockIndex 265), ByShape.mark95, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 95), (blockIndex 266), ByShape.mark95, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 95), (blockIndex 267), ByShape.mark95, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 95), (blockIndex 268), ByShape.mark95, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 95), (blockIndex 269), ByShape.mark95, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 95), (blockIndex 270), ByShape.mark95, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 95), (blockIndex 271), ByShape.mark95, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 95), (blockIndex 272), ByShape.mark95, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 95), (blockIndex 273), ByShape.mark95, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 95), (blockIndex 274), ByShape.mark95, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 275), ByShape.mark95, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 276), ByShape.mark95, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 277), ByShape.mark95, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 278), ByShape.mark95, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 279), ByShape.mark95, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 95), (blockIndex 280), ByShape.mark95, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 95), (blockIndex 281), ByShape.mark95, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 282), ByShape.mark95, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 283), ByShape.mark95, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 95), (blockIndex 284), ByShape.mark95, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 95), (blockIndex 285), ByShape.mark95, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 286), ByShape.mark95, ByShape.mark286, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 95), (blockIndex 287), ByShape.mark95, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 288), ByShape.mark95, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 289), ByShape.mark95, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 95), (blockIndex 290), ByShape.mark95, ByShape.mark290, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 95), (blockIndex 291), ByShape.mark95, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 292), ByShape.mark95, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 293), ByShape.mark95, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 294), ByShape.mark95, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 95), (blockIndex 295), ByShape.mark95, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15136
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15168


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 296), ByShape.mark95, ByShape.mark296, ByShape.template174, [
      (EN.Certificate.SharedKeys.v14689,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 297), ByShape.mark95, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 298), ByShape.mark95, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 299), ByShape.mark95, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 300), ByShape.mark95, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 301), ByShape.mark95, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 302), ByShape.mark95, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 303), ByShape.mark95, ByShape.mark303, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 304), ByShape.mark95, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 95), (blockIndex 305), ByShape.mark95, ByShape.mark305, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 306), ByShape.mark95, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 307), ByShape.mark95, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 308), ByShape.mark95, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 309), ByShape.mark95, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 95), (blockIndex 310), ByShape.mark95, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 311), ByShape.mark95, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 312), ByShape.mark95, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 313), ByShape.mark95, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 314), ByShape.mark95, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 315), ByShape.mark95, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 95), (blockIndex 316), ByShape.mark95, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 95), (blockIndex 317), ByShape.mark95, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 318), ByShape.mark95, ByShape.mark318, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 319), ByShape.mark95, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 320), ByShape.mark95, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 321), ByShape.mark95, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 322), ByShape.mark95, ByShape.mark322, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 95), (blockIndex 323), ByShape.mark95, ByShape.mark323, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 324), ByShape.mark95, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 95), (blockIndex 325), ByShape.mark95, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 326), ByShape.mark95, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 95), (blockIndex 327), ByShape.mark95, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15168
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15200


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 328), ByShape.mark95, ByShape.mark328, ByShape.template177, [
      (EN.Certificate.SharedKeys.v15301,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 329), ByShape.mark95, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 330), ByShape.mark95, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 331), ByShape.mark95, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 332), ByShape.mark95, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 333), ByShape.mark95, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 334), ByShape.mark95, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 95), (blockIndex 335), ByShape.mark95, ByShape.mark335, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 336), ByShape.mark95, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 95), (blockIndex 337), ByShape.mark95, ByShape.mark337, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 95), (blockIndex 338), ByShape.mark95, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 96), (blockIndex 96), ByShape.mark96, ByShape.mark96, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 96), (blockIndex 97), ByShape.mark96, ByShape.mark97, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 98), ByShape.mark96, ByShape.mark98, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 96), (blockIndex 99), ByShape.mark96, ByShape.mark99, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 100), ByShape.mark96, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 96), (blockIndex 101), ByShape.mark96, ByShape.mark101, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 102), ByShape.mark96, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 96), (blockIndex 103), ByShape.mark96, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 96), (blockIndex 104), ByShape.mark96, ByShape.mark104, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 105), ByShape.mark96, ByShape.mark105, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 106), ByShape.mark96, ByShape.mark106, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 107), ByShape.mark96, ByShape.mark107, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 108), ByShape.mark96, ByShape.mark108, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 109), ByShape.mark96, ByShape.mark109, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 110), ByShape.mark96, ByShape.mark110, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 111), ByShape.mark96, ByShape.mark111, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 112), ByShape.mark96, ByShape.mark112, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 96), (blockIndex 113), ByShape.mark96, ByShape.mark113, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 114), ByShape.mark96, ByShape.mark114, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 115), ByShape.mark96, ByShape.mark115, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 116), ByShape.mark96, ByShape.mark116, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15200
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15232


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 117), ByShape.mark96, ByShape.mark117, ByShape.template181, [
      (EN.Certificate.SharedKeys.v19649,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v32667,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 118), ByShape.mark96, ByShape.mark118, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 119), ByShape.mark96, ByShape.mark119, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 120), ByShape.mark96, ByShape.mark120, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 121), ByShape.mark96, ByShape.mark121, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 96), (blockIndex 122), ByShape.mark96, ByShape.mark122, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 123), ByShape.mark96, ByShape.mark123, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 124), ByShape.mark96, ByShape.mark124, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 125), ByShape.mark96, ByShape.mark125, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 126), ByShape.mark96, ByShape.mark126, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 127), ByShape.mark96, ByShape.mark127, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 128), ByShape.mark96, ByShape.mark128, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 129), ByShape.mark96, ByShape.mark129, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 130), ByShape.mark96, ByShape.mark130, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 131), ByShape.mark96, ByShape.mark131, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 96), (blockIndex 132), ByShape.mark96, ByShape.mark132, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 133), ByShape.mark96, ByShape.mark133, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 134), ByShape.mark96, ByShape.mark134, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 135), ByShape.mark96, ByShape.mark135, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 136), ByShape.mark96, ByShape.mark136, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 137), ByShape.mark96, ByShape.mark137, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 138), ByShape.mark96, ByShape.mark138, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 96), (blockIndex 139), ByShape.mark96, ByShape.mark139, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 96), (blockIndex 140), ByShape.mark96, ByShape.mark140, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 96), (blockIndex 141), ByShape.mark96, ByShape.mark141, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 142), ByShape.mark96, ByShape.mark142, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 143), ByShape.mark96, ByShape.mark143, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 144), ByShape.mark96, ByShape.mark144, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 145), ByShape.mark96, ByShape.mark145, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 96), (blockIndex 146), ByShape.mark96, ByShape.mark146, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 147), ByShape.mark96, ByShape.mark147, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 148), ByShape.mark96, ByShape.mark148, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15232
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15264


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 149), ByShape.mark96, ByShape.mark149, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26832,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v38213,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 96), (blockIndex 150), ByShape.mark96, ByShape.mark150, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 96), (blockIndex 151), ByShape.mark96, ByShape.mark151, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 96), (blockIndex 152), ByShape.mark96, ByShape.mark152, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 96), (blockIndex 153), ByShape.mark96, ByShape.mark153, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 96), (blockIndex 154), ByShape.mark96, ByShape.mark154, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 96), (blockIndex 155), ByShape.mark96, ByShape.mark155, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 96), (blockIndex 156), ByShape.mark96, ByShape.mark156, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 96), (blockIndex 157), ByShape.mark96, ByShape.mark157, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 96), (blockIndex 158), ByShape.mark96, ByShape.mark158, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 96), (blockIndex 159), ByShape.mark96, ByShape.mark159, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 96), (blockIndex 160), ByShape.mark96, ByShape.mark160, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 96), (blockIndex 161), ByShape.mark96, ByShape.mark161, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 162), ByShape.mark96, ByShape.mark162, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 163), ByShape.mark96, ByShape.mark163, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 164), ByShape.mark96, ByShape.mark164, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 165), ByShape.mark96, ByShape.mark165, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 166), ByShape.mark96, ByShape.mark166, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 167), ByShape.mark96, ByShape.mark167, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 168), ByShape.mark96, ByShape.mark168, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 96), (blockIndex 169), ByShape.mark96, ByShape.mark169, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 96), (blockIndex 170), ByShape.mark96, ByShape.mark170, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 96), (blockIndex 171), ByShape.mark96, ByShape.mark171, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 96), (blockIndex 172), ByShape.mark96, ByShape.mark172, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 173), ByShape.mark96, ByShape.mark173, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 174), ByShape.mark96, ByShape.mark174, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 175), ByShape.mark96, ByShape.mark175, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 176), ByShape.mark96, ByShape.mark176, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 177), ByShape.mark96, ByShape.mark177, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 178), ByShape.mark96, ByShape.mark178, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 179), ByShape.mark96, ByShape.mark179, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 180), ByShape.mark96, ByShape.mark180, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15264
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15296


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 181), ByShape.mark96, ByShape.mark181, ByShape.template191, [
      (EN.Certificate.SharedKeys.v22530,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
      (EN.Certificate.SharedKeys.v38265,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 182), ByShape.mark96, ByShape.mark182, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 183), ByShape.mark96, ByShape.mark183, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 184), ByShape.mark96, ByShape.mark184, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 96), (blockIndex 185), ByShape.mark96, ByShape.mark185, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 186), ByShape.mark96, ByShape.mark186, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 96), (blockIndex 187), ByShape.mark96, ByShape.mark187, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 188), ByShape.mark96, ByShape.mark188, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 189), ByShape.mark96, ByShape.mark189, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 190), ByShape.mark96, ByShape.mark190, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 191), ByShape.mark96, ByShape.mark191, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 96), (blockIndex 192), ByShape.mark96, ByShape.mark192, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 193), ByShape.mark96, ByShape.mark193, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 194), ByShape.mark96, ByShape.mark194, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 96), (blockIndex 195), ByShape.mark96, ByShape.mark195, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 96), (blockIndex 196), ByShape.mark96, ByShape.mark196, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 197), ByShape.mark96, ByShape.mark197, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 198), ByShape.mark96, ByShape.mark198, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 96), (blockIndex 199), ByShape.mark96, ByShape.mark199, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 200), ByShape.mark96, ByShape.mark200, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 96), (blockIndex 201), ByShape.mark96, ByShape.mark201, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 96), (blockIndex 202), ByShape.mark96, ByShape.mark202, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 203), ByShape.mark96, ByShape.mark203, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 96), (blockIndex 204), ByShape.mark96, ByShape.mark204, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 205), ByShape.mark96, ByShape.mark205, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 206), ByShape.mark96, ByShape.mark206, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 207), ByShape.mark96, ByShape.mark207, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 208), ByShape.mark96, ByShape.mark208, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 209), ByShape.mark96, ByShape.mark209, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 210), ByShape.mark96, ByShape.mark210, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 211), ByShape.mark96, ByShape.mark211, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 212), ByShape.mark96, ByShape.mark212, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15296
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15328


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 213), ByShape.mark96, ByShape.mark213, ByShape.template194, [
      (EN.Certificate.SharedKeys.v30903,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
      (EN.Certificate.SharedKeys.v39008,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 214), ByShape.mark96, ByShape.mark214, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 96), (blockIndex 215), ByShape.mark96, ByShape.mark215, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 216), ByShape.mark96, ByShape.mark216, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 217), ByShape.mark96, ByShape.mark217, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 218), ByShape.mark96, ByShape.mark218, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 219), ByShape.mark96, ByShape.mark219, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 220), ByShape.mark96, ByShape.mark220, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 221), ByShape.mark96, ByShape.mark221, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 222), ByShape.mark96, ByShape.mark222, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 223), ByShape.mark96, ByShape.mark223, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 96), (blockIndex 224), ByShape.mark96, ByShape.mark224, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 225), ByShape.mark96, ByShape.mark225, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 226), ByShape.mark96, ByShape.mark226, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 227), ByShape.mark96, ByShape.mark227, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 228), ByShape.mark96, ByShape.mark228, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 229), ByShape.mark96, ByShape.mark229, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 230), ByShape.mark96, ByShape.mark230, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 231), ByShape.mark96, ByShape.mark231, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 232), ByShape.mark96, ByShape.mark232, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 233), ByShape.mark96, ByShape.mark233, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 96), (blockIndex 234), ByShape.mark96, ByShape.mark234, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 235), ByShape.mark96, ByShape.mark235, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 236), ByShape.mark96, ByShape.mark236, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 237), ByShape.mark96, ByShape.mark237, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 238), ByShape.mark96, ByShape.mark238, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 239), ByShape.mark96, ByShape.mark239, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 240), ByShape.mark96, ByShape.mark240, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 241), ByShape.mark96, ByShape.mark241, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 242), ByShape.mark96, ByShape.mark242, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 243), ByShape.mark96, ByShape.mark243, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 96), (blockIndex 244), ByShape.mark96, ByShape.mark244, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15328
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1536


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 28), ByShape.mark8, ByShape.mark28, ByShape.template219, [
      (EN.Certificate.SharedKeys.v05710,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 29), ByShape.mark8, ByShape.mark29, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 30), ByShape.mark8, ByShape.mark30, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 31), ByShape.mark8, ByShape.mark31, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 32), ByShape.mark8, ByShape.mark32, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 33), ByShape.mark8, ByShape.mark33, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 34), ByShape.mark8, ByShape.mark34, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 35), ByShape.mark8, ByShape.mark35, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 36), ByShape.mark8, ByShape.mark36, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 37), ByShape.mark8, ByShape.mark37, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 38), ByShape.mark8, ByShape.mark38, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 39), ByShape.mark8, ByShape.mark39, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 8), (blockIndex 40), ByShape.mark8, ByShape.mark40, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 41), ByShape.mark8, ByShape.mark41, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 8), (blockIndex 42), ByShape.mark8, ByShape.mark42, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 43), ByShape.mark8, ByShape.mark43, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 44), ByShape.mark8, ByShape.mark44, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 8), (blockIndex 45), ByShape.mark8, ByShape.mark45, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 8), (blockIndex 46), ByShape.mark8, ByShape.mark46, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 47), ByShape.mark8, ByShape.mark47, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 48), ByShape.mark8, ByShape.mark48, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 49), ByShape.mark8, ByShape.mark49, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 50), ByShape.mark8, ByShape.mark50, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 51), ByShape.mark8, ByShape.mark51, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 52), ByShape.mark8, ByShape.mark52, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 53), ByShape.mark8, ByShape.mark53, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 54), ByShape.mark8, ByShape.mark54, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 55), ByShape.mark8, ByShape.mark55, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 56), ByShape.mark8, ByShape.mark56, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 57), ByShape.mark8, ByShape.mark57, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 58), ByShape.mark8, ByShape.mark58, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 59), ByShape.mark8, ByShape.mark59, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1536
end
end
end
