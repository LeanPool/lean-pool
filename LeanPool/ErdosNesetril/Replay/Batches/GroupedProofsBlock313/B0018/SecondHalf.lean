/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock313.B0018.FirstHalf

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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Replay.Keys.P043

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6976


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 135), mark59, mark135, template394, [
      (EN.Certificate.SharedKeys.v21846, maskMove404), (EN.Certificate.SharedKeys.v24663,
      maskMove1035)]⟩,
     ⟨(blockIndex 59), (blockIndex 136), mark59, mark136, template394, [
       (EN.Certificate.SharedKeys.v21845, maskMove404), (EN.Certificate.SharedKeys.v24650,
       maskMove1035)]⟩,
     ⟨(blockIndex 59), (blockIndex 137), mark59, mark137, template394, [
       (EN.Certificate.SharedKeys.v21838, maskMove404), (EN.Certificate.SharedKeys.v24666,
       maskMove1035)]⟩,
     ⟨(blockIndex 59), (blockIndex 138), mark59, mark138, template394, [
       (EN.Certificate.SharedKeys.v21832, maskMove404), (EN.Certificate.SharedKeys.v24658,
       maskMove1036)]⟩,
     ⟨(blockIndex 59), (blockIndex 139), mark59, mark139, template394, [
       (EN.Certificate.SharedKeys.v21847, maskMove404), (EN.Certificate.SharedKeys.v24665,
       maskMove1035)]⟩,
     ⟨(blockIndex 59), (blockIndex 140), mark59, mark140, template395, [
       (EN.Certificate.SharedKeys.v24463, maskMove412), (EN.Certificate.SharedKeys.v24857,
       maskMove1043)]⟩,
     ⟨(blockIndex 59), (blockIndex 141), mark59, mark141, template395, [
       (EN.Certificate.SharedKeys.v24462, maskMove413), (EN.Certificate.SharedKeys.v24856,
       maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 142), mark59, mark142, template395, [
       (EN.Certificate.SharedKeys.v24463, maskMove413), (EN.Certificate.SharedKeys.v24858,
       maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 143), mark59, mark143, template395, [
       (EN.Certificate.SharedKeys.v24465, maskMove413), (EN.Certificate.SharedKeys.v24862,
       maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 144), mark59, mark144, template395, [
       (EN.Certificate.SharedKeys.v24464, maskMove413), (EN.Certificate.SharedKeys.v24859,
       maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 145), mark59, mark145, template395, [
       (EN.Certificate.SharedKeys.v24465, maskMove412), (EN.Certificate.SharedKeys.v24861,
       maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 146), mark59, mark146, template396, [
       (EN.Certificate.SharedKeys.v24489, maskMove418), (EN.Certificate.SharedKeys.v24874,
       maskMove1048)]⟩,
     ⟨(blockIndex 59), (blockIndex 147), mark59, mark147, template396, [
       (EN.Certificate.SharedKeys.v24488, maskMove418), (EN.Certificate.SharedKeys.v24873,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 148), mark59, mark148, template396, [
       (EN.Certificate.SharedKeys.v24490, maskMove418), (EN.Certificate.SharedKeys.v24875,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 149), mark59, mark149, template396, [
       (EN.Certificate.SharedKeys.v24481, maskMove418), (EN.Certificate.SharedKeys.v24870,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 150), mark59, mark150, template396, [
       (EN.Certificate.SharedKeys.v24493, maskMove418), (EN.Certificate.SharedKeys.v24879,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 151), mark59, mark151, template396, [
       (EN.Certificate.SharedKeys.v24491, maskMove418), (EN.Certificate.SharedKeys.v24876,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 152), mark59, mark152, template396, [
       (EN.Certificate.SharedKeys.v24492, maskMove418), (EN.Certificate.SharedKeys.v24878,
       maskMove1049)]⟩,
     ⟨(blockIndex 59), (blockIndex 153), mark59, mark153, template397, [
       (EN.Certificate.SharedKeys.v24697, maskMove426), (EN.Certificate.SharedKeys.v24917,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 154), mark59, mark154, template397, [
       (EN.Certificate.SharedKeys.v24696, maskMove426), (EN.Certificate.SharedKeys.v24921,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 155), mark59, mark155, template397, [
       (EN.Certificate.SharedKeys.v24698, maskMove426), (EN.Certificate.SharedKeys.v24922,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 156), mark59, mark156, template397, [
       (EN.Certificate.SharedKeys.v24700, maskMove426), (EN.Certificate.SharedKeys.v24923,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 157), mark59, mark157, template397, [
       (EN.Certificate.SharedKeys.v24678, maskMove426), (EN.Certificate.SharedKeys.v24891,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 158), mark59, mark158, template397, [
       (EN.Certificate.SharedKeys.v24685, maskMove426), (EN.Certificate.SharedKeys.v24906,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 159), mark59, mark159, template397, [
       (EN.Certificate.SharedKeys.v24691, maskMove426), (EN.Certificate.SharedKeys.v24912,
       maskMove1059)]⟩,
     ⟨(blockIndex 59), (blockIndex 160), mark59, mark160, template398, [
       (EN.Certificate.SharedKeys.v24742, maskMove429), (EN.Certificate.SharedKeys.v24972,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 161), mark59, mark161, template398, [
       (EN.Certificate.SharedKeys.v24741, maskMove429), (EN.Certificate.SharedKeys.v24976,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 162), mark59, mark162, template398, [
       (EN.Certificate.SharedKeys.v24743, maskMove429), (EN.Certificate.SharedKeys.v24977,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 163), mark59, mark163, template398, [
       (EN.Certificate.SharedKeys.v24715, maskMove429), (EN.Certificate.SharedKeys.v24937,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 164), mark59, mark164, template398, [
       (EN.Certificate.SharedKeys.v24745, maskMove429), (EN.Certificate.SharedKeys.v24978,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 165), mark59, mark165, template398, [
       (EN.Certificate.SharedKeys.v24723, maskMove429), (EN.Certificate.SharedKeys.v24946,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 166), mark59, mark166, template398, [
       (EN.Certificate.SharedKeys.v24730, maskMove429), (EN.Certificate.SharedKeys.v24961,
       maskMove1062)]⟩] (by checked_rfl)

end Representatives6976

namespace Representatives7008


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 167), mark59, mark167, template398, [
      (EN.Certificate.SharedKeys.v24736, maskMove429), (EN.Certificate.SharedKeys.v24967,
      maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 168), mark59, mark168, template399, [
       (EN.Certificate.SharedKeys.v18058, maskMove553), (EN.Certificate.SharedKeys.v24697,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 169), mark59, mark169, template399, [
       (EN.Certificate.SharedKeys.v18055, maskMove553), (EN.Certificate.SharedKeys.v24701,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 170), mark59, mark170, template399, [
       (EN.Certificate.SharedKeys.v18060, maskMove553), (EN.Certificate.SharedKeys.v24702,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 171), mark59, mark171, template399, [
       (EN.Certificate.SharedKeys.v18059, maskMove553), (EN.Certificate.SharedKeys.v24703,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 172), mark59, mark172, template399, [
       (EN.Certificate.SharedKeys.v18056, maskMove553), (EN.Certificate.SharedKeys.v24679,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 173), mark59, mark173, template399, [
       (EN.Certificate.SharedKeys.v18061, maskMove553), (EN.Certificate.SharedKeys.v24692,
       maskMove1237)]⟩,
     ⟨(blockIndex 59), (blockIndex 174), mark59, mark174, template400, [
       (EN.Certificate.SharedKeys.v21825, maskMove555), (EN.Certificate.SharedKeys.v24742,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 175), mark59, mark175, template400, [
       (EN.Certificate.SharedKeys.v21822, maskMove555), (EN.Certificate.SharedKeys.v24746,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 176), mark59, mark176, template400, [
       (EN.Certificate.SharedKeys.v21828, maskMove555), (EN.Certificate.SharedKeys.v24747,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 177), mark59, mark177, template400, [
       (EN.Certificate.SharedKeys.v21827, maskMove555), (EN.Certificate.SharedKeys.v24716,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 178), mark59, mark178, template400, [
       (EN.Certificate.SharedKeys.v21826, maskMove555), (EN.Certificate.SharedKeys.v24748,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 179), mark59, mark179, template400, [
       (EN.Certificate.SharedKeys.v21823, maskMove555), (EN.Certificate.SharedKeys.v24724,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 180), mark59, mark180, template400, [
       (EN.Certificate.SharedKeys.v21829, maskMove555), (EN.Certificate.SharedKeys.v24737,
       maskMove1240)]⟩,
     ⟨(blockIndex 59), (blockIndex 181), mark59, mark181, template401, [
       (EN.Certificate.SharedKeys.v18832, maskMove562), (EN.Certificate.SharedKeys.v24787,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 182), mark59, mark182, template401, [
       (EN.Certificate.SharedKeys.v18829, maskMove563), (EN.Certificate.SharedKeys.v24791,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 183), mark59, mark183, template401, [
       (EN.Certificate.SharedKeys.v18835, maskMove563), (EN.Certificate.SharedKeys.v24792,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 184), mark59, mark184, template401, [
       (EN.Certificate.SharedKeys.v18834, maskMove563), (EN.Certificate.SharedKeys.v24793,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 185), mark59, mark185, template401, [
       (EN.Certificate.SharedKeys.v18833, maskMove564), (EN.Certificate.SharedKeys.v24761,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 186), mark59, mark186, template401, [
       (EN.Certificate.SharedKeys.v18830, maskMove563), (EN.Certificate.SharedKeys.v24769,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 187), mark59, mark187, template401, [
       (EN.Certificate.SharedKeys.v18836, maskMove563), (EN.Certificate.SharedKeys.v24782,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 188), mark59, mark188, template402, [
       (EN.Certificate.SharedKeys.v22486, maskMove567), (EN.Certificate.SharedKeys.v24842,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 189), mark59, mark189, template402, [
       (EN.Certificate.SharedKeys.v22483, maskMove568), (EN.Certificate.SharedKeys.v24846,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 190), mark59, mark190, template402, [
       (EN.Certificate.SharedKeys.v22490, maskMove568), (EN.Certificate.SharedKeys.v24847,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 191), mark59, mark191, template402, [
       (EN.Certificate.SharedKeys.v22489, maskMove568), (EN.Certificate.SharedKeys.v24807,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 192), mark59, mark192, template402, [
       (EN.Certificate.SharedKeys.v22488, maskMove568), (EN.Certificate.SharedKeys.v24848,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 193), mark59, mark193, template402, [
       (EN.Certificate.SharedKeys.v22487, maskMove569), (EN.Certificate.SharedKeys.v24816,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 194), mark59, mark194, template402, [
       (EN.Certificate.SharedKeys.v22484, maskMove568), (EN.Certificate.SharedKeys.v24824,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 195), mark59, mark195, template402, [
       (EN.Certificate.SharedKeys.v22491, maskMove568), (EN.Certificate.SharedKeys.v24837,
       maskMove1252)]⟩,
     ⟨(blockIndex 59), (blockIndex 196), mark59, mark196, template403, [
       (EN.Certificate.SharedKeys.v24628, maskMove605), (EN.Certificate.SharedKeys.v24917,
       maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 197), mark59, mark197, template403, [
       (EN.Certificate.SharedKeys.v24627, maskMove605), (EN.Certificate.SharedKeys.v24916,
       maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 198), mark59, mark198, template403, [
       (EN.Certificate.SharedKeys.v24629, maskMove605), (EN.Certificate.SharedKeys.v24918,
       maskMove1283)]⟩] (by checked_rfl)

end Representatives7008

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7040


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 199), mark59, mark199, template403, [
      (EN.Certificate.SharedKeys.v24634, maskMove605), (EN.Certificate.SharedKeys.v24920,
      maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 200), mark59, mark200, template403, [
       (EN.Certificate.SharedKeys.v24631, maskMove605), (EN.Certificate.SharedKeys.v24898,
       maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 201), mark59, mark201, template403, [
       (EN.Certificate.SharedKeys.v24630, maskMove605), (EN.Certificate.SharedKeys.v24890,
       maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 202), mark59, mark202, template403, [
       (EN.Certificate.SharedKeys.v24632, maskMove605), (EN.Certificate.SharedKeys.v24911,
       maskMove1283)]⟩,
     ⟨(blockIndex 59), (blockIndex 203), mark59, mark203, template404, [
       (EN.Certificate.SharedKeys.v24655, maskMove608), (EN.Certificate.SharedKeys.v24972,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), mark59, mark204, template404, [
       (EN.Certificate.SharedKeys.v24654, maskMove608), (EN.Certificate.SharedKeys.v24971,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), mark59, mark205, template404, [
       (EN.Certificate.SharedKeys.v24656, maskMove608), (EN.Certificate.SharedKeys.v24973,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), mark59, mark206, template404, [
       (EN.Certificate.SharedKeys.v24649, maskMove608), (EN.Certificate.SharedKeys.v24936,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 207), mark59, mark207, template404, [
       (EN.Certificate.SharedKeys.v24661, maskMove608), (EN.Certificate.SharedKeys.v24975,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), mark59, mark208, template404, [
       (EN.Certificate.SharedKeys.v24658, maskMove608), (EN.Certificate.SharedKeys.v24953,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), mark59, mark209, template404, [
       (EN.Certificate.SharedKeys.v24657, maskMove608), (EN.Certificate.SharedKeys.v24945,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), mark59, mark210, template404, [
       (EN.Certificate.SharedKeys.v24659, maskMove608), (EN.Certificate.SharedKeys.v24966,
       maskMove1287)]⟩,
     ⟨(blockIndex 59), (blockIndex 211), mark59, mark211, template405, [
       (EN.Certificate.SharedKeys.v24787, maskMove616), (EN.Certificate.SharedKeys.v25009,
       maskMove1296)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), mark59, mark212, template405, [
       (EN.Certificate.SharedKeys.v24786, maskMove616), (EN.Certificate.SharedKeys.v25008,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), mark59, mark213, template405, [
       (EN.Certificate.SharedKeys.v24788, maskMove616), (EN.Certificate.SharedKeys.v25010,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 214), mark59, mark214, template405, [
       (EN.Certificate.SharedKeys.v24790, maskMove616), (EN.Certificate.SharedKeys.v25012,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 215), mark59, mark215, template405, [
       (EN.Certificate.SharedKeys.v24768, maskMove616), (EN.Certificate.SharedKeys.v24992,
       maskMove1296)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), mark59, mark216, template405, [
       (EN.Certificate.SharedKeys.v24775, maskMove616), (EN.Certificate.SharedKeys.v24999,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), mark59, mark217, template405, [
       (EN.Certificate.SharedKeys.v24760, maskMove616), (EN.Certificate.SharedKeys.v24991,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), mark59, mark218, template405, [
       (EN.Certificate.SharedKeys.v24781, maskMove616), (EN.Certificate.SharedKeys.v25005,
       maskMove1297)]⟩,
     ⟨(blockIndex 59), (blockIndex 219), mark59, mark219, template406, [
       (EN.Certificate.SharedKeys.v24842, maskMove619), (EN.Certificate.SharedKeys.v25047,
       maskMove1300)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), mark59, mark220, template406, [
       (EN.Certificate.SharedKeys.v24841, maskMove619), (EN.Certificate.SharedKeys.v25046,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 221), mark59, mark221, template406, [
       (EN.Certificate.SharedKeys.v24843, maskMove619), (EN.Certificate.SharedKeys.v25048,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), mark59, mark222, template406, [
       (EN.Certificate.SharedKeys.v24806, maskMove619), (EN.Certificate.SharedKeys.v25021,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 223), mark59, mark223, template406, [
       (EN.Certificate.SharedKeys.v24845, maskMove619), (EN.Certificate.SharedKeys.v25050,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), mark59, mark224, template406, [
       (EN.Certificate.SharedKeys.v24823, maskMove619), (EN.Certificate.SharedKeys.v25030,
       maskMove1300)]⟩,
     ⟨(blockIndex 59), (blockIndex 225), mark59, mark225, template406, [
       (EN.Certificate.SharedKeys.v24830, maskMove619), (EN.Certificate.SharedKeys.v25037,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), mark59, mark226, template406, [
       (EN.Certificate.SharedKeys.v24815, maskMove619), (EN.Certificate.SharedKeys.v25029,
       maskMove1301)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), mark59, mark227, template406, [
       (EN.Certificate.SharedKeys.v24836, maskMove619), (EN.Certificate.SharedKeys.v25043,
       maskMove1301)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), mark60, mark60, template355, [
       (EN.Certificate.SharedKeys.v00804, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 61), mark60, mark61, template356, [
       (EN.Certificate.SharedKeys.v04730, maskMove32)]⟩,
     ⟨(blockIndex 60), (blockIndex 62), mark60, mark62, template355, [
       (EN.Certificate.SharedKeys.v00841, maskMove1)]⟩] (by checked_rfl)

end Representatives7040

namespace Representatives7072


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 63), mark60, mark63, template356, [
      (EN.Certificate.SharedKeys.v04736, maskMove32)]⟩,
     ⟨(blockIndex 60), (blockIndex 64), mark60, mark64, template356, [
       (EN.Certificate.SharedKeys.v04737, maskMove33)]⟩,
     ⟨(blockIndex 60), (blockIndex 65), mark60, mark65, template357, [
       (EN.Certificate.SharedKeys.v04767, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 66), mark60, mark66, template357, [
       (EN.Certificate.SharedKeys.v04799, maskMove34)]⟩,
     ⟨(blockIndex 60), (blockIndex 67), mark60, mark67, template357, [
       (EN.Certificate.SharedKeys.v04819, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 68), mark60, mark68, template357, [
       (EN.Certificate.SharedKeys.v04798, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 69), mark60, mark69, template357, [
       (EN.Certificate.SharedKeys.v04825, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 70), mark60, mark70, template357, [
       (EN.Certificate.SharedKeys.v04831, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 71), mark60, mark71, template358, [
       (EN.Certificate.SharedKeys.v05004, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 72), mark60, mark72, template358, [
       (EN.Certificate.SharedKeys.v05022, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 73), mark60, mark73, template358, [
       (EN.Certificate.SharedKeys.v05047, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 74), mark60, mark74, template358, [
       (EN.Certificate.SharedKeys.v05053, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 75), mark60, mark75, template358, [
       (EN.Certificate.SharedKeys.v05034, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 76), mark60, mark76, template358, [
       (EN.Certificate.SharedKeys.v05058, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 77), mark60, mark77, template359, [
       (EN.Certificate.SharedKeys.v05237, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 78), mark60, mark78, template359, [
       (EN.Certificate.SharedKeys.v05314, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 79), mark60, mark79, template359, [
       (EN.Certificate.SharedKeys.v05342, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 80), mark60, mark80, template359, [
       (EN.Certificate.SharedKeys.v05279, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 81), mark60, mark81, template359, [
       (EN.Certificate.SharedKeys.v05356, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 82), mark60, mark82, template359, [
       (EN.Certificate.SharedKeys.v05349, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 83), mark60, mark83, template359, [
       (EN.Certificate.SharedKeys.v05363, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 84), mark60, mark84, template360, [
       (EN.Certificate.SharedKeys.v05423, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 85), mark60, mark85, template360, [
       (EN.Certificate.SharedKeys.v05424, maskMove40)]⟩,
     ⟨(blockIndex 60), (blockIndex 86), mark60, mark86, template360, [
       (EN.Certificate.SharedKeys.v05451, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 87), mark60, mark87, template360, [
       (EN.Certificate.SharedKeys.v05462, maskMove40)]⟩,
     ⟨(blockIndex 60), (blockIndex 88), mark60, mark88, template360, [
       (EN.Certificate.SharedKeys.v05456, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 89), mark60, mark89, template360, [
       (EN.Certificate.SharedKeys.v05461, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 90), mark60, mark90, template361, [
       (EN.Certificate.SharedKeys.v05555, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 91), mark60, mark91, template361, [
       (EN.Certificate.SharedKeys.v05590, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 92), mark60, mark92, template361, [
       (EN.Certificate.SharedKeys.v05618, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 93), mark60, mark93, template361, [
       (EN.Certificate.SharedKeys.v05513, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 94), mark60, mark94, template361, [
       (EN.Certificate.SharedKeys.v05639, maskMove41)]⟩] (by checked_rfl)

end Representatives7072

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7104


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 95), mark60, mark95, template361, [
      (EN.Certificate.SharedKeys.v05625, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 96), mark60, mark96, template361, [
       (EN.Certificate.SharedKeys.v05632, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 97), mark60, mark97, template362, [
       (EN.Certificate.SharedKeys.v06223, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 98), mark60, mark98, template362, [
       (EN.Certificate.SharedKeys.v06265, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 99), mark60, mark99, template362, [
       (EN.Certificate.SharedKeys.v06300, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 100), mark60, mark100, template362, [
       (EN.Certificate.SharedKeys.v06328, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 101), mark60, mark101, template362, [
       (EN.Certificate.SharedKeys.v06307, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 102), mark60, mark102, template362, [
       (EN.Certificate.SharedKeys.v06314, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 103), mark60, mark103, template362, [
       (EN.Certificate.SharedKeys.v06321, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 104), mark60, mark104, template363, [
       (EN.Certificate.SharedKeys.v06475, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 105), mark60, mark105, template363, [
       (EN.Certificate.SharedKeys.v06517, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), mark60, mark106, template363, [
       (EN.Certificate.SharedKeys.v06552, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), mark60, mark107, template363, [
       (EN.Certificate.SharedKeys.v06426, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), mark60, mark108, template363, [
       (EN.Certificate.SharedKeys.v06580, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), mark60, mark109, template363, [
       (EN.Certificate.SharedKeys.v06559, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), mark60, mark110, template363, [
       (EN.Certificate.SharedKeys.v06566, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), mark60, mark111, template363, [
       (EN.Certificate.SharedKeys.v06573, maskMove43)]⟩,
     ⟨(blockIndex 60), (blockIndex 114), mark60, mark114, template364, [
       (EN.Certificate.SharedKeys.v00826, maskMove0)]⟩,
     ⟨(blockIndex 60), (blockIndex 115), mark60, mark115, template365, [
       (EN.Certificate.SharedKeys.v04707, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 118), mark60, mark118, template364, [
       (EN.Certificate.SharedKeys.v00843, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 119), mark60, mark119, template365, [
       (EN.Certificate.SharedKeys.v04721, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 120), mark60, mark120, template365, [
       (EN.Certificate.SharedKeys.v04714, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 121), mark60, mark121, template366, [
       (EN.Certificate.SharedKeys.v04758, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), mark60, mark122, template366, [
       (EN.Certificate.SharedKeys.v04796, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), mark60, mark123, template366, [
       (EN.Certificate.SharedKeys.v04783, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), mark60, mark124, template366, [
       (EN.Certificate.SharedKeys.v04790, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 125), mark60, mark125, template366, [
       (EN.Certificate.SharedKeys.v04803, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), mark60, mark126, template366, [
       (EN.Certificate.SharedKeys.v04810, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 127), mark60, mark127, template367, [
       (EN.Certificate.SharedKeys.v04995, maskMove48)]⟩,
     ⟨(blockIndex 60), (blockIndex 128), mark60, mark128, template367, [
       (EN.Certificate.SharedKeys.v05020, maskMove48)]⟩,
     ⟨(blockIndex 60), (blockIndex 129), mark60, mark129, template367, [
       (EN.Certificate.SharedKeys.v05013, maskMove48)]⟩,
     ⟨(blockIndex 60), (blockIndex 130), mark60, mark130, template367, [
       (EN.Certificate.SharedKeys.v05031, maskMove48)]⟩] (by checked_rfl)

end Representatives7104

namespace Representatives7136


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 131), mark60, mark131, template367, [
      (EN.Certificate.SharedKeys.v05027, maskMove48)]⟩,
     ⟨(blockIndex 60), (blockIndex 132), mark60, mark132, template367, [
       (EN.Certificate.SharedKeys.v05038, maskMove48)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), mark60, mark133, template368, [
       (EN.Certificate.SharedKeys.v05228, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), mark60, mark134, template368, [
       (EN.Certificate.SharedKeys.v05312, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), mark60, mark135, template368, [
       (EN.Certificate.SharedKeys.v05305, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 136), mark60, mark136, template368, [
       (EN.Certificate.SharedKeys.v05270, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 137), mark60, mark137, template368, [
       (EN.Certificate.SharedKeys.v05326, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 138), mark60, mark138, template368, [
       (EN.Certificate.SharedKeys.v05319, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), mark60, mark139, template368, [
       (EN.Certificate.SharedKeys.v05333, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), mark60, mark140, template369, [
       (EN.Certificate.SharedKeys.v05417, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), mark60, mark141, template369, [
       (EN.Certificate.SharedKeys.v05422, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), mark60, mark142, template369, [
       (EN.Certificate.SharedKeys.v05410, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), mark60, mark143, template369, [
       (EN.Certificate.SharedKeys.v05436, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), mark60, mark144, template369, [
       (EN.Certificate.SharedKeys.v05429, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), mark60, mark145, template369, [
       (EN.Certificate.SharedKeys.v05443, maskMove52)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), mark60, mark146, template370, [
       (EN.Certificate.SharedKeys.v05547, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), mark60, mark147, template370, [
       (EN.Certificate.SharedKeys.v05589, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), mark60, mark148, template370, [
       (EN.Certificate.SharedKeys.v05582, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), mark60, mark149, template370, [
       (EN.Certificate.SharedKeys.v05505, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), mark60, mark150, template370, [
       (EN.Certificate.SharedKeys.v05610, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 151), mark60, mark151, template370, [
       (EN.Certificate.SharedKeys.v05596, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 152), mark60, mark152, template370, [
       (EN.Certificate.SharedKeys.v05603, maskMove53)]⟩,
     ⟨(blockIndex 60), (blockIndex 153), mark60, mark153, template371, [
       (EN.Certificate.SharedKeys.v06215, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 154), mark60, mark154, template371, [
       (EN.Certificate.SharedKeys.v06264, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 155), mark60, mark155, template371, [
       (EN.Certificate.SharedKeys.v06257, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 156), mark60, mark156, template371, [
       (EN.Certificate.SharedKeys.v06292, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 157), mark60, mark157, template371, [
       (EN.Certificate.SharedKeys.v06271, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 158), mark60, mark158, template371, [
       (EN.Certificate.SharedKeys.v06278, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 159), mark60, mark159, template371, [
       (EN.Certificate.SharedKeys.v06285, maskMove54)]⟩,
     ⟨(blockIndex 60), (blockIndex 160), mark60, mark160, template372, [
       (EN.Certificate.SharedKeys.v06467, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 161), mark60, mark161, template372, [
       (EN.Certificate.SharedKeys.v06516, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 162), mark60, mark162, template372, [
       (EN.Certificate.SharedKeys.v06509, maskMove55)]⟩] (by checked_rfl)

end Representatives7136

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7168


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 163), mark60, mark163, template372, [
      (EN.Certificate.SharedKeys.v06418, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 164), mark60, mark164, template372, [
       (EN.Certificate.SharedKeys.v06544, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 165), mark60, mark165, template372, [
       (EN.Certificate.SharedKeys.v06523, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 166), mark60, mark166, template372, [
       (EN.Certificate.SharedKeys.v06530, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 167), mark60, mark167, template372, [
       (EN.Certificate.SharedKeys.v06537, maskMove55)]⟩,
     ⟨(blockIndex 60), (blockIndex 168), mark60, mark168, template373, [
       (EN.Certificate.SharedKeys.v07018, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 169), mark60, mark169, template373, [
       (EN.Certificate.SharedKeys.v07045, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 170), mark60, mark170, template373, [
       (EN.Certificate.SharedKeys.v07038, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 171), mark60, mark171, template373, [
       (EN.Certificate.SharedKeys.v07065, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 172), mark60, mark172, template373, [
       (EN.Certificate.SharedKeys.v07058, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 173), mark60, mark173, template373, [
       (EN.Certificate.SharedKeys.v07051, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 174), mark60, mark174, template374, [
       (EN.Certificate.SharedKeys.v07136, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 175), mark60, mark175, template374, [
       (EN.Certificate.SharedKeys.v07163, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 176), mark60, mark176, template374, [
       (EN.Certificate.SharedKeys.v07156, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 177), mark60, mark177, template374, [
       (EN.Certificate.SharedKeys.v07110, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 178), mark60, mark178, template374, [
       (EN.Certificate.SharedKeys.v07183, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 179), mark60, mark179, template374, [
       (EN.Certificate.SharedKeys.v07176, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 180), mark60, mark180, template374, [
       (EN.Certificate.SharedKeys.v07169, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 181), mark60, mark181, template375, [
       (EN.Certificate.SharedKeys.v07414, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 182), mark60, mark182, template375, [
       (EN.Certificate.SharedKeys.v07446, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 183), mark60, mark183, template375, [
       (EN.Certificate.SharedKeys.v07439, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 184), mark60, mark184, template375, [
       (EN.Certificate.SharedKeys.v07463, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 185), mark60, mark185, template375, [
       (EN.Certificate.SharedKeys.v07426, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 186), mark60, mark186, template375, [
       (EN.Certificate.SharedKeys.v07458, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 187), mark60, mark187, template375, [
       (EN.Certificate.SharedKeys.v07452, maskMove61)]⟩,
     ⟨(blockIndex 60), (blockIndex 188), mark60, mark188, template376, [
       (EN.Certificate.SharedKeys.v07504, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 189), mark60, mark189, template376, [
       (EN.Certificate.SharedKeys.v07536, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 190), mark60, mark190, template376, [
       (EN.Certificate.SharedKeys.v07529, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 191), mark60, mark191, template376, [
       (EN.Certificate.SharedKeys.v07486, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 192), mark60, mark192, template376, [
       (EN.Certificate.SharedKeys.v07553, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 193), mark60, mark193, template376, [
       (EN.Certificate.SharedKeys.v07516, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 194), mark60, mark194, template376, [
       (EN.Certificate.SharedKeys.v07548, maskMove65)]⟩] (by checked_rfl)

end Representatives7168

namespace Representatives7200


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 195), mark60, mark195, template376, [
      (EN.Certificate.SharedKeys.v07542, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 196), mark60, mark196, template377, [
       (EN.Certificate.SharedKeys.v07571, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 197), mark60, mark197, template377, [
       (EN.Certificate.SharedKeys.v07602, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 198), mark60, mark198, template377, [
       (EN.Certificate.SharedKeys.v07595, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 199), mark60, mark199, template377, [
       (EN.Certificate.SharedKeys.v07617, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 200), mark60, mark200, template377, [
       (EN.Certificate.SharedKeys.v07582, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 201), mark60, mark201, template377, [
       (EN.Certificate.SharedKeys.v07613, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 202), mark60, mark202, template377, [
       (EN.Certificate.SharedKeys.v07608, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 203), mark60, mark203, template378, [
       (EN.Certificate.SharedKeys.v07655, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 204), mark60, mark204, template378, [
       (EN.Certificate.SharedKeys.v07686, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 205), mark60, mark205, template378, [
       (EN.Certificate.SharedKeys.v07679, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 206), mark60, mark206, template378, [
       (EN.Certificate.SharedKeys.v07638, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 207), mark60, mark207, template378, [
       (EN.Certificate.SharedKeys.v07701, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 208), mark60, mark208, template378, [
       (EN.Certificate.SharedKeys.v07666, maskMove75)]⟩,
     ⟨(blockIndex 60), (blockIndex 209), mark60, mark209, template378, [
       (EN.Certificate.SharedKeys.v07697, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 210), mark60, mark210, template378, [
       (EN.Certificate.SharedKeys.v07692, maskMove73)]⟩,
     ⟨(blockIndex 60), (blockIndex 211), mark60, mark211, template379, [
       (EN.Certificate.SharedKeys.v07829, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 212), mark60, mark212, template379, [
       (EN.Certificate.SharedKeys.v07849, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 213), mark60, mark213, template379, [
       (EN.Certificate.SharedKeys.v07842, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 214), mark60, mark214, template379, [
       (EN.Certificate.SharedKeys.v07855, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 215), mark60, mark215, template379, [
       (EN.Certificate.SharedKeys.v07737, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 216), mark60, mark216, template379, [
       (EN.Certificate.SharedKeys.v07769, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 217), mark60, mark217, template379, [
       (EN.Certificate.SharedKeys.v07810, maskMove76)]⟩,
     ⟨(blockIndex 60), (blockIndex 218), mark60, mark218, template379, [
       (EN.Certificate.SharedKeys.v07802, maskMove77)]⟩,
     ⟨(blockIndex 60), (blockIndex 219), mark60, mark219, template380, [
       (EN.Certificate.SharedKeys.v08029, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 220), mark60, mark220, template380, [
       (EN.Certificate.SharedKeys.v08049, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 221), mark60, mark221, template380, [
       (EN.Certificate.SharedKeys.v08042, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 222), mark60, mark222, template380, [
       (EN.Certificate.SharedKeys.v07899, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 223), mark60, mark223, template380, [
       (EN.Certificate.SharedKeys.v08055, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 224), mark60, mark224, template380, [
       (EN.Certificate.SharedKeys.v07937, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 225), mark60, mark225, template380, [
       (EN.Certificate.SharedKeys.v07969, maskMove79)]⟩,
     ⟨(blockIndex 60), (blockIndex 226), mark60, mark226, template380, [
       (EN.Certificate.SharedKeys.v08010, maskMove78)]⟩] (by checked_rfl)

end Representatives7200

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7232


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 227), mark60, mark227, template380, [
      (EN.Certificate.SharedKeys.v08002, maskMove79)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), mark61, mark61, template381, [
       (EN.Certificate.SharedKeys.v16227, maskMove258), (EN.Certificate.SharedKeys.v21632,
       maskMove906)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), mark61, mark62, template382, [
       (EN.Certificate.SharedKeys.v04736, maskMove32)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), mark61, mark63, template381, [
       (EN.Certificate.SharedKeys.v16228, maskMove258), (EN.Certificate.SharedKeys.v21633,
       maskMove906)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), mark61, mark64, template381, [
       (EN.Certificate.SharedKeys.v16222, maskMove259), (EN.Certificate.SharedKeys.v21634,
       maskMove907)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), mark61, mark65, template383, [
       (EN.Certificate.SharedKeys.v16703, maskMove260), (EN.Certificate.SharedKeys.v21645,
       maskMove908)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), mark61, mark66, template383, [
       (EN.Certificate.SharedKeys.v16697, maskMove260), (EN.Certificate.SharedKeys.v21651,
       maskMove908)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), mark61, mark67, template383, [
       (EN.Certificate.SharedKeys.v16712, maskMove260), (EN.Certificate.SharedKeys.v21656,
       maskMove908)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), mark61, mark68, template383, [
       (EN.Certificate.SharedKeys.v16708, maskMove260), (EN.Certificate.SharedKeys.v21651,
       maskMove909)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), mark61, mark69, template383, [
       (EN.Certificate.SharedKeys.v16715, maskMove260), (EN.Certificate.SharedKeys.v21657,
       maskMove908)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), mark61, mark70, template383, [
       (EN.Certificate.SharedKeys.v16713, maskMove260), (EN.Certificate.SharedKeys.v21658,
       maskMove908)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), mark61, mark71, template384, [
       (EN.Certificate.SharedKeys.v16865, maskMove263), (EN.Certificate.SharedKeys.v21803,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), mark61, mark72, template384, [
       (EN.Certificate.SharedKeys.v16865, maskMove264), (EN.Certificate.SharedKeys.v21807,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), mark61, mark73, template384, [
       (EN.Certificate.SharedKeys.v16874, maskMove263), (EN.Certificate.SharedKeys.v21813,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), mark61, mark74, template384, [
       (EN.Certificate.SharedKeys.v16873, maskMove263), (EN.Certificate.SharedKeys.v21814,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), mark61, mark75, template384, [
       (EN.Certificate.SharedKeys.v16870, maskMove263), (EN.Certificate.SharedKeys.v21809,
       maskMove916)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), mark61, mark76, template384, [
       (EN.Certificate.SharedKeys.v16870, maskMove264), (EN.Certificate.SharedKeys.v21815,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), mark61, mark77, template385, [
       (EN.Certificate.SharedKeys.v17945, maskMove266), (EN.Certificate.SharedKeys.v21861,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 78), mark61, mark78, template385, [
       (EN.Certificate.SharedKeys.v17945, maskMove267), (EN.Certificate.SharedKeys.v21876,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 79), mark61, mark79, template385, [
       (EN.Certificate.SharedKeys.v17954, maskMove266), (EN.Certificate.SharedKeys.v21882,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 80), mark61, mark80, template385, [
       (EN.Certificate.SharedKeys.v17951, maskMove266), (EN.Certificate.SharedKeys.v21869,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 81), mark61, mark81, template385, [
       (EN.Certificate.SharedKeys.v17956, maskMove266), (EN.Certificate.SharedKeys.v21884,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 82), mark61, mark82, template385, [
       (EN.Certificate.SharedKeys.v17955, maskMove266), (EN.Certificate.SharedKeys.v21883,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 83), mark61, mark83, template385, [
       (EN.Certificate.SharedKeys.v17955, maskMove267), (EN.Certificate.SharedKeys.v21885,
       maskMove919)]⟩,
     ⟨(blockIndex 61), (blockIndex 84), mark61, mark84, template386, [
       (EN.Certificate.SharedKeys.v17980, maskMove274), (EN.Certificate.SharedKeys.v22154,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 85), mark61, mark85, template386, [
       (EN.Certificate.SharedKeys.v17977, maskMove274), (EN.Certificate.SharedKeys.v22147,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 86), mark61, mark86, template386, [
       (EN.Certificate.SharedKeys.v17985, maskMove274), (EN.Certificate.SharedKeys.v22160,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 87), mark61, mark87, template386, [
       (EN.Certificate.SharedKeys.v17988, maskMove274), (EN.Certificate.SharedKeys.v22162,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 88), mark61, mark88, template386, [
       (EN.Certificate.SharedKeys.v17987, maskMove274), (EN.Certificate.SharedKeys.v22161,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 89), mark61, mark89, template386, [
       (EN.Certificate.SharedKeys.v17982, maskMove275), (EN.Certificate.SharedKeys.v22163,
       maskMove928)]⟩,
     ⟨(blockIndex 61), (blockIndex 90), mark61, mark90, template387, [
       (EN.Certificate.SharedKeys.v18099, maskMove277), (EN.Certificate.SharedKeys.v22244,
       maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 91), mark61, mark91, template387, [
       (EN.Certificate.SharedKeys.v18086, maskMove277), (EN.Certificate.SharedKeys.v22237,
       maskMove931)]⟩] (by checked_rfl)

end Representatives7232

namespace Representatives7264


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 92), mark61, mark92, template387, [
      (EN.Certificate.SharedKeys.v18104, maskMove277), (EN.Certificate.SharedKeys.v22250,
      maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 93), mark61, mark93, template387, [
       (EN.Certificate.SharedKeys.v18093, maskMove277), (EN.Certificate.SharedKeys.v22229,
       maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 94), mark61, mark94, template387, [
       (EN.Certificate.SharedKeys.v18108, maskMove277), (EN.Certificate.SharedKeys.v22252,
       maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 95), mark61, mark95, template387, [
       (EN.Certificate.SharedKeys.v18107, maskMove277), (EN.Certificate.SharedKeys.v22251,
       maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 96), mark61, mark96, template387, [
       (EN.Certificate.SharedKeys.v18105, maskMove277), (EN.Certificate.SharedKeys.v22253,
       maskMove931)]⟩,
     ⟨(blockIndex 61), (blockIndex 97), mark61, mark97, template388, [
       (EN.Certificate.SharedKeys.v21807, maskMove287), (EN.Certificate.SharedKeys.v24214,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 98), mark61, mark98, template388, [
       (EN.Certificate.SharedKeys.v21803, maskMove287), (EN.Certificate.SharedKeys.v24214,
       maskMove939)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), mark61, mark99, template388, [
       (EN.Certificate.SharedKeys.v21813, maskMove287), (EN.Certificate.SharedKeys.v24221,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), mark61, mark100, template388, [
       (EN.Certificate.SharedKeys.v21817, maskMove287), (EN.Certificate.SharedKeys.v24224,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), mark61, mark101, template388, [
       (EN.Certificate.SharedKeys.v21815, maskMove287), (EN.Certificate.SharedKeys.v24222,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), mark61, mark102, template388, [
       (EN.Certificate.SharedKeys.v21816, maskMove287), (EN.Certificate.SharedKeys.v24223,
       maskMove939)]⟩,
     ⟨(blockIndex 61), (blockIndex 103), mark61, mark103, template388, [
       (EN.Certificate.SharedKeys.v21809, maskMove288), (EN.Certificate.SharedKeys.v24222,
       maskMove939)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), mark61, mark104, template389, [
       (EN.Certificate.SharedKeys.v21876, maskMove290), (EN.Certificate.SharedKeys.v24245,
       maskMove942)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), mark61, mark105, template389, [
       (EN.Certificate.SharedKeys.v21861, maskMove290), (EN.Certificate.SharedKeys.v24245,
       maskMove943)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), mark61, mark106, template389, [
       (EN.Certificate.SharedKeys.v21882, maskMove290), (EN.Certificate.SharedKeys.v24252,
       maskMove942)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), mark61, mark107, template389, [
       (EN.Certificate.SharedKeys.v21869, maskMove290), (EN.Certificate.SharedKeys.v24239,
       maskMove942)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), mark61, mark108, template389, [
       (EN.Certificate.SharedKeys.v21887, maskMove290), (EN.Certificate.SharedKeys.v24255,
       maskMove942)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), mark61, mark109, template389, [
       (EN.Certificate.SharedKeys.v21885, maskMove290), (EN.Certificate.SharedKeys.v24253,
       maskMove942)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), mark61, mark110, template389, [
       (EN.Certificate.SharedKeys.v21886, maskMove290), (EN.Certificate.SharedKeys.v24254,
       maskMove943)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), mark61, mark111, template389, [
       (EN.Certificate.SharedKeys.v21883, maskMove290), (EN.Certificate.SharedKeys.v24253,
       maskMove943)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), mark61, mark115, template390, [
       (EN.Certificate.SharedKeys.v17920, maskMove390), (EN.Certificate.SharedKeys.v24468,
       maskMove1028)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), mark61, mark118, template391, [
       (EN.Certificate.SharedKeys.v04733, maskMove32)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), mark61, mark119, template390, [
       (EN.Certificate.SharedKeys.v17921, maskMove388), (EN.Certificate.SharedKeys.v24472,
       maskMove1028)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), mark61, mark120, template390, [
       (EN.Certificate.SharedKeys.v17919, maskMove388), (EN.Certificate.SharedKeys.v24471,
       maskMove1028)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), mark61, mark121, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove391), (EN.Certificate.SharedKeys.v24490,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), mark61, mark122, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove393), (EN.Certificate.SharedKeys.v24496,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), mark61, mark123, template392, [
       (EN.Certificate.SharedKeys.v21762, maskMove391), (EN.Certificate.SharedKeys.v24501,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), mark61, mark124, template392, [
       (EN.Certificate.SharedKeys.v21763, maskMove391), (EN.Certificate.SharedKeys.v24483,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), mark61, mark125, template392, [
       (EN.Certificate.SharedKeys.v21760, maskMove391), (EN.Certificate.SharedKeys.v24505,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), mark61, mark126, template392, [
       (EN.Certificate.SharedKeys.v21764, maskMove391), (EN.Certificate.SharedKeys.v24503,
       maskMove1029)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), mark61, mark127, template393, [
       (EN.Certificate.SharedKeys.v18060, maskMove401), (EN.Certificate.SharedKeys.v24629,
       maskMove1032)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), mark61, mark128, template393, [
       (EN.Certificate.SharedKeys.v18075, maskMove401), (EN.Certificate.SharedKeys.v24636,
       maskMove1032)]⟩] (by checked_rfl)

end Representatives7264

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7296


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 129), mark61, mark129, template393, [
      (EN.Certificate.SharedKeys.v18080, maskMove401), (EN.Certificate.SharedKeys.v24641,
      maskMove1032)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), mark61, mark130, template393, [
       (EN.Certificate.SharedKeys.v18071, maskMove401), (EN.Certificate.SharedKeys.v24643,
       maskMove1032)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), mark61, mark131, template393, [
       (EN.Certificate.SharedKeys.v18066, maskMove401), (EN.Certificate.SharedKeys.v24632,
       maskMove1033)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), mark61, mark132, template393, [
       (EN.Certificate.SharedKeys.v18081, maskMove401), (EN.Certificate.SharedKeys.v24642,
       maskMove1032)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), mark61, mark133, template394, [
       (EN.Certificate.SharedKeys.v21828, maskMove404), (EN.Certificate.SharedKeys.v24656,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), mark61, mark134, template394, [
       (EN.Certificate.SharedKeys.v21846, maskMove404), (EN.Certificate.SharedKeys.v24663,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), mark61, mark135, template394, [
       (EN.Certificate.SharedKeys.v21855, maskMove404), (EN.Certificate.SharedKeys.v24668,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), mark61, mark136, template394, [
       (EN.Certificate.SharedKeys.v21853, maskMove404), (EN.Certificate.SharedKeys.v24651,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), mark61, mark137, template394, [
       (EN.Certificate.SharedKeys.v21841, maskMove404), (EN.Certificate.SharedKeys.v24670,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), mark61, mark138, template394, [
       (EN.Certificate.SharedKeys.v21835, maskMove404), (EN.Certificate.SharedKeys.v24659,
       maskMove1036)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), mark61, mark139, template394, [
       (EN.Certificate.SharedKeys.v21856, maskMove404), (EN.Certificate.SharedKeys.v24669,
       maskMove1035)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), mark61, mark140, template395, [
       (EN.Certificate.SharedKeys.v24468, maskMove413), (EN.Certificate.SharedKeys.v24858,
       maskMove1043)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), mark61, mark141, template395, [
       (EN.Certificate.SharedKeys.v24463, maskMove413), (EN.Certificate.SharedKeys.v24858,
       maskMove1044)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), mark61, mark142, template395, [
       (EN.Certificate.SharedKeys.v24467, maskMove413), (EN.Certificate.SharedKeys.v24864,
       maskMove1043)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), mark61, mark143, template395, [
       (EN.Certificate.SharedKeys.v24470, maskMove413), (EN.Certificate.SharedKeys.v24866,
       maskMove1044)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), mark61, mark144, template395, [
       (EN.Certificate.SharedKeys.v24469, maskMove413), (EN.Certificate.SharedKeys.v24861,
       maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), mark61, mark145, template395, [
       (EN.Certificate.SharedKeys.v24471, maskMove413), (EN.Certificate.SharedKeys.v24865,
       maskMove1043)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), mark61, mark146, template396, [
       (EN.Certificate.SharedKeys.v24496, maskMove418), (EN.Certificate.SharedKeys.v24875,
       maskMove1048)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), mark61, mark147, template396, [
       (EN.Certificate.SharedKeys.v24490, maskMove418), (EN.Certificate.SharedKeys.v24875,
       maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), mark61, mark148, template396, [
       (EN.Certificate.SharedKeys.v24501, maskMove418), (EN.Certificate.SharedKeys.v24881,
       maskMove1048)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), mark61, mark149, template396, [
       (EN.Certificate.SharedKeys.v24483, maskMove418), (EN.Certificate.SharedKeys.v24871,
       maskMove1048)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), mark61, mark150, template396, [
       (EN.Certificate.SharedKeys.v24504, maskMove418), (EN.Certificate.SharedKeys.v24883,
       maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), mark61, mark151, template396, [
       (EN.Certificate.SharedKeys.v24502, maskMove418), (EN.Certificate.SharedKeys.v24878,
       maskMove1051)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), mark61, mark152, template396, [
       (EN.Certificate.SharedKeys.v24503, maskMove418), (EN.Certificate.SharedKeys.v24882,
       maskMove1048)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), mark61, mark153, template397, [
       (EN.Certificate.SharedKeys.v24702, maskMove426), (EN.Certificate.SharedKeys.v24918,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), mark61, mark154, template397, [
       (EN.Certificate.SharedKeys.v24698, maskMove426), (EN.Certificate.SharedKeys.v24922,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), mark61, mark155, template397, [
       (EN.Certificate.SharedKeys.v24705, maskMove426), (EN.Certificate.SharedKeys.v24925,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), mark61, mark156, template397, [
       (EN.Certificate.SharedKeys.v24707, maskMove426), (EN.Certificate.SharedKeys.v24926,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), mark61, mark157, template397, [
       (EN.Certificate.SharedKeys.v24680, maskMove426), (EN.Certificate.SharedKeys.v24892,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), mark61, mark158, template397, [
       (EN.Certificate.SharedKeys.v24687, maskMove426), (EN.Certificate.SharedKeys.v24907,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), mark61, mark159, template397, [
       (EN.Certificate.SharedKeys.v24693, maskMove426), (EN.Certificate.SharedKeys.v24913,
       maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), mark61, mark160, template398, [
       (EN.Certificate.SharedKeys.v24747, maskMove429), (EN.Certificate.SharedKeys.v24973,
       maskMove1062)]⟩] (by checked_rfl)

end Representatives7296

namespace Representatives7328


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 161), mark61, mark161, template398, [
      (EN.Certificate.SharedKeys.v24743, maskMove429), (EN.Certificate.SharedKeys.v24977,
      maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), mark61, mark162, template398, [
       (EN.Certificate.SharedKeys.v24750, maskMove429), (EN.Certificate.SharedKeys.v24980,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), mark61, mark163, template398, [
       (EN.Certificate.SharedKeys.v24717, maskMove429), (EN.Certificate.SharedKeys.v24938,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), mark61, mark164, template398, [
       (EN.Certificate.SharedKeys.v24752, maskMove429), (EN.Certificate.SharedKeys.v24981,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 165), mark61, mark165, template398, [
       (EN.Certificate.SharedKeys.v24725, maskMove429), (EN.Certificate.SharedKeys.v24947,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 166), mark61, mark166, template398, [
       (EN.Certificate.SharedKeys.v24732, maskMove429), (EN.Certificate.SharedKeys.v24962,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 167), mark61, mark167, template398, [
       (EN.Certificate.SharedKeys.v24738, maskMove429), (EN.Certificate.SharedKeys.v24968,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 168), mark61, mark168, template399, [
       (EN.Certificate.SharedKeys.v18075, maskMove553), (EN.Certificate.SharedKeys.v24698,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 169), mark61, mark169, template399, [
       (EN.Certificate.SharedKeys.v18060, maskMove553), (EN.Certificate.SharedKeys.v24702,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 170), mark61, mark170, template399, [
       (EN.Certificate.SharedKeys.v18080, maskMove553), (EN.Certificate.SharedKeys.v24705,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 171), mark61, mark171, template399, [
       (EN.Certificate.SharedKeys.v18078, maskMove553), (EN.Certificate.SharedKeys.v24706,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 172), mark61, mark172, template399, [
       (EN.Certificate.SharedKeys.v18066, maskMove553), (EN.Certificate.SharedKeys.v24680,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 173), mark61, mark173, template399, [
       (EN.Certificate.SharedKeys.v18081, maskMove553), (EN.Certificate.SharedKeys.v24693,
       maskMove1237)]⟩,
     ⟨(blockIndex 61), (blockIndex 174), mark61, mark174, template400, [
       (EN.Certificate.SharedKeys.v21846, maskMove555), (EN.Certificate.SharedKeys.v24743,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 175), mark61, mark175, template400, [
       (EN.Certificate.SharedKeys.v21828, maskMove555), (EN.Certificate.SharedKeys.v24747,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 176), mark61, mark176, template400, [
       (EN.Certificate.SharedKeys.v21855, maskMove555), (EN.Certificate.SharedKeys.v24750,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 177), mark61, mark177, template400, [
       (EN.Certificate.SharedKeys.v21853, maskMove555), (EN.Certificate.SharedKeys.v24717,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 178), mark61, mark178, template400, [
       (EN.Certificate.SharedKeys.v21850, maskMove555), (EN.Certificate.SharedKeys.v24751,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 179), mark61, mark179, template400, [
       (EN.Certificate.SharedKeys.v21835, maskMove555), (EN.Certificate.SharedKeys.v24725,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), mark61, mark180, template400, [
       (EN.Certificate.SharedKeys.v21856, maskMove555), (EN.Certificate.SharedKeys.v24738,
       maskMove1240)]⟩,
     ⟨(blockIndex 61), (blockIndex 181), mark61, mark181, template401, [
       (EN.Certificate.SharedKeys.v18835, maskMove562), (EN.Certificate.SharedKeys.v24788,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), mark61, mark182, template401, [
       (EN.Certificate.SharedKeys.v18835, maskMove563), (EN.Certificate.SharedKeys.v24792,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), mark61, mark183, template401, [
       (EN.Certificate.SharedKeys.v18840, maskMove562), (EN.Certificate.SharedKeys.v24795,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), mark61, mark184, template401, [
       (EN.Certificate.SharedKeys.v18839, maskMove562), (EN.Certificate.SharedKeys.v24796,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), mark61, mark185, template401, [
       (EN.Certificate.SharedKeys.v18836, maskMove564), (EN.Certificate.SharedKeys.v24762,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 186), mark61, mark186, template401, [
       (EN.Certificate.SharedKeys.v18836, maskMove565), (EN.Certificate.SharedKeys.v24770,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 187), mark61, mark187, template401, [
       (EN.Certificate.SharedKeys.v18841, maskMove562), (EN.Certificate.SharedKeys.v24783,
       maskMove1247)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), mark61, mark188, template402, [
       (EN.Certificate.SharedKeys.v22490, maskMove567), (EN.Certificate.SharedKeys.v24843,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 189), mark61, mark189, template402, [
       (EN.Certificate.SharedKeys.v22490, maskMove568), (EN.Certificate.SharedKeys.v24847,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), mark61, mark190, template402, [
       (EN.Certificate.SharedKeys.v22498, maskMove567), (EN.Certificate.SharedKeys.v24850,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 191), mark61, mark191, template402, [
       (EN.Certificate.SharedKeys.v22497, maskMove567), (EN.Certificate.SharedKeys.v24808,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), mark61, mark192, template402, [
       (EN.Certificate.SharedKeys.v22495, maskMove567), (EN.Certificate.SharedKeys.v24851,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives7328

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7360


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 193), mark61, mark193, template402, [
      (EN.Certificate.SharedKeys.v22491, maskMove569), (EN.Certificate.SharedKeys.v24817,
      maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), mark61, mark194, template402, [
       (EN.Certificate.SharedKeys.v22491, maskMove570), (EN.Certificate.SharedKeys.v24825,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 195), mark61, mark195, template402, [
       (EN.Certificate.SharedKeys.v22499, maskMove567), (EN.Certificate.SharedKeys.v24838,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), mark61, mark196, template403, [
       (EN.Certificate.SharedKeys.v24636, maskMove605), (EN.Certificate.SharedKeys.v24922,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), mark61, mark197, template403, [
       (EN.Certificate.SharedKeys.v24629, maskMove605), (EN.Certificate.SharedKeys.v24918,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 198), mark61, mark198, template403, [
       (EN.Certificate.SharedKeys.v24641, maskMove605), (EN.Certificate.SharedKeys.v24925,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 199), mark61, mark199, template403, [
       (EN.Certificate.SharedKeys.v24644, maskMove605), (EN.Certificate.SharedKeys.v24927,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), mark61, mark200, template403, [
       (EN.Certificate.SharedKeys.v24638, maskMove606), (EN.Certificate.SharedKeys.v24900,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 201), mark61, mark201, template403, [
       (EN.Certificate.SharedKeys.v24632, maskMove606), (EN.Certificate.SharedKeys.v24892,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 202), mark61, mark202, template403, [
       (EN.Certificate.SharedKeys.v24642, maskMove605), (EN.Certificate.SharedKeys.v24913,
       maskMove1283)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), mark61, mark203, template404, [
       (EN.Certificate.SharedKeys.v24663, maskMove608), (EN.Certificate.SharedKeys.v24977,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), mark61, mark204, template404, [
       (EN.Certificate.SharedKeys.v24656, maskMove608), (EN.Certificate.SharedKeys.v24973,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 205), mark61, mark205, template404, [
       (EN.Certificate.SharedKeys.v24668, maskMove608), (EN.Certificate.SharedKeys.v24980,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), mark61, mark206, template404, [
       (EN.Certificate.SharedKeys.v24651, maskMove608), (EN.Certificate.SharedKeys.v24938,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), mark61, mark207, template404, [
       (EN.Certificate.SharedKeys.v24671, maskMove608), (EN.Certificate.SharedKeys.v24982,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), mark61, mark208, template404, [
       (EN.Certificate.SharedKeys.v24665, maskMove609), (EN.Certificate.SharedKeys.v24955,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), mark61, mark209, template404, [
       (EN.Certificate.SharedKeys.v24659, maskMove609), (EN.Certificate.SharedKeys.v24947,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), mark61, mark210, template404, [
       (EN.Certificate.SharedKeys.v24669, maskMove608), (EN.Certificate.SharedKeys.v24968,
       maskMove1287)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), mark61, mark211, template405, [
       (EN.Certificate.SharedKeys.v24792, maskMove616), (EN.Certificate.SharedKeys.v25010,
       maskMove1296)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), mark61, mark212, template405, [
       (EN.Certificate.SharedKeys.v24788, maskMove616), (EN.Certificate.SharedKeys.v25010,
       maskMove1297)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), mark61, mark213, template405, [
       (EN.Certificate.SharedKeys.v24795, maskMove616), (EN.Certificate.SharedKeys.v25013,
       maskMove1296)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), mark61, mark214, template405, [
       (EN.Certificate.SharedKeys.v24797, maskMove616), (EN.Certificate.SharedKeys.v25014,
       maskMove1296)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), mark61, mark215, template405, [
       (EN.Certificate.SharedKeys.v24770, maskMove616), (EN.Certificate.SharedKeys.v24993,
       maskMove1296)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), mark61, mark216, template405, [
       (EN.Certificate.SharedKeys.v24777, maskMove616), (EN.Certificate.SharedKeys.v25001,
       maskMove1297)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), mark61, mark217, template405, [
       (EN.Certificate.SharedKeys.v24762, maskMove616), (EN.Certificate.SharedKeys.v24993,
       maskMove1297)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), mark61, mark218, template405, [
       (EN.Certificate.SharedKeys.v24783, maskMove616), (EN.Certificate.SharedKeys.v25006,
       maskMove1296)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), mark61, mark219, template406, [
       (EN.Certificate.SharedKeys.v24847, maskMove619), (EN.Certificate.SharedKeys.v25048,
       maskMove1300)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), mark61, mark220, template406, [
       (EN.Certificate.SharedKeys.v24843, maskMove619), (EN.Certificate.SharedKeys.v25048,
       maskMove1301)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), mark61, mark221, template406, [
       (EN.Certificate.SharedKeys.v24850, maskMove619), (EN.Certificate.SharedKeys.v25051,
       maskMove1300)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), mark61, mark222, template406, [
       (EN.Certificate.SharedKeys.v24808, maskMove619), (EN.Certificate.SharedKeys.v25022,
       maskMove1300)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), mark61, mark223, template406, [
       (EN.Certificate.SharedKeys.v24852, maskMove619), (EN.Certificate.SharedKeys.v25052,
       maskMove1300)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), mark61, mark224, template406, [
       (EN.Certificate.SharedKeys.v24825, maskMove619), (EN.Certificate.SharedKeys.v25031,
       maskMove1300)]⟩] (by checked_rfl)

end Representatives7360

namespace Representatives7392


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 225), mark61, mark225, template406, [
      (EN.Certificate.SharedKeys.v24832, maskMove619), (EN.Certificate.SharedKeys.v25039,
      maskMove1301)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), mark61, mark226, template406, [
       (EN.Certificate.SharedKeys.v24817, maskMove619), (EN.Certificate.SharedKeys.v25031,
       maskMove1301)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), mark61, mark227, template406, [
       (EN.Certificate.SharedKeys.v24838, maskMove619), (EN.Certificate.SharedKeys.v25044,
       maskMove1300)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), mark62, mark62, template355, [
       (EN.Certificate.SharedKeys.v00862, maskMove1)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), mark62, mark63, template356, [
       (EN.Certificate.SharedKeys.v04743, maskMove32)]⟩,
     ⟨(blockIndex 62), (blockIndex 64), mark62, mark64, template356, [
       (EN.Certificate.SharedKeys.v04749, maskMove32)]⟩,
     ⟨(blockIndex 62), (blockIndex 65), mark62, mark65, template357, [
       (EN.Certificate.SharedKeys.v04773, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 66), mark62, mark66, template357, [
       (EN.Certificate.SharedKeys.v04806, maskMove34)]⟩,
     ⟨(blockIndex 62), (blockIndex 67), mark62, mark67, template357, [
       (EN.Certificate.SharedKeys.v04825, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 68), mark62, mark68, template357, [
       (EN.Certificate.SharedKeys.v04805, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 69), mark62, mark69, template357, [
       (EN.Certificate.SharedKeys.v04837, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 70), mark62, mark70, template357, [
       (EN.Certificate.SharedKeys.v04843, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 71), mark62, mark71, template358, [
       (EN.Certificate.SharedKeys.v05005, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 72), mark62, mark72, template358, [
       (EN.Certificate.SharedKeys.v05033, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 73), mark62, mark73, template358, [
       (EN.Certificate.SharedKeys.v05053, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 74), mark62, mark74, template358, [
       (EN.Certificate.SharedKeys.v05048, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 75), mark62, mark75, template358, [
       (EN.Certificate.SharedKeys.v05023, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 76), mark62, mark76, template358, [
       (EN.Certificate.SharedKeys.v05059, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 77), mark62, mark77, template359, [
       (EN.Certificate.SharedKeys.v05251, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 78), mark62, mark78, template359, [
       (EN.Certificate.SharedKeys.v05328, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 79), mark62, mark79, template359, [
       (EN.Certificate.SharedKeys.v05356, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 80), mark62, mark80, template359, [
       (EN.Certificate.SharedKeys.v05293, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 81), mark62, mark81, template359, [
       (EN.Certificate.SharedKeys.v05391, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 82), mark62, mark82, template359, [
       (EN.Certificate.SharedKeys.v05377, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 83), mark62, mark83, template359, [
       (EN.Certificate.SharedKeys.v05398, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 84), mark62, mark84, template360, [
       (EN.Certificate.SharedKeys.v05444, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 85), mark62, mark85, template360, [
       (EN.Certificate.SharedKeys.v05438, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 86), mark62, mark86, template360, [
       (EN.Certificate.SharedKeys.v05462, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 87), mark62, mark87, template360, [
       (EN.Certificate.SharedKeys.v05481, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 88), mark62, mark88, template360, [
       (EN.Certificate.SharedKeys.v05474, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 89), mark62, mark89, template360, [
       (EN.Certificate.SharedKeys.v05487, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 90), mark62, mark90, template361, [
       (EN.Certificate.SharedKeys.v05576, maskMove41)]⟩] (by checked_rfl)

end Representatives7392

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7424


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 91), mark62, mark91, template361, [
      (EN.Certificate.SharedKeys.v05611, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 92), mark62, mark92, template361, [
       (EN.Certificate.SharedKeys.v05639, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 93), mark62, mark93, template361, [
       (EN.Certificate.SharedKeys.v05534, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 94), mark62, mark94, template361, [
       (EN.Certificate.SharedKeys.v05681, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 95), mark62, mark95, template361, [
       (EN.Certificate.SharedKeys.v05660, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 96), mark62, mark96, template361, [
       (EN.Certificate.SharedKeys.v05674, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 97), mark62, mark97, template362, [
       (EN.Certificate.SharedKeys.v06251, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 98), mark62, mark98, template362, [
       (EN.Certificate.SharedKeys.v06293, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 99), mark62, mark99, template362, [
       (EN.Certificate.SharedKeys.v06328, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 100), mark62, mark100, template362, [
       (EN.Certificate.SharedKeys.v06398, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 101), mark62, mark101, template362, [
       (EN.Certificate.SharedKeys.v06356, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 102), mark62, mark102, template362, [
       (EN.Certificate.SharedKeys.v06377, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 103), mark62, mark103, template362, [
       (EN.Certificate.SharedKeys.v06391, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 104), mark62, mark104, template363, [
       (EN.Certificate.SharedKeys.v06503, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 105), mark62, mark105, template363, [
       (EN.Certificate.SharedKeys.v06545, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 106), mark62, mark106, template363, [
       (EN.Certificate.SharedKeys.v06580, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), mark62, mark107, template363, [
       (EN.Certificate.SharedKeys.v06454, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), mark62, mark108, template363, [
       (EN.Certificate.SharedKeys.v06650, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), mark62, mark109, template363, [
       (EN.Certificate.SharedKeys.v06608, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), mark62, mark110, template363, [
       (EN.Certificate.SharedKeys.v06629, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 111), mark62, mark111, template363, [
       (EN.Certificate.SharedKeys.v06643, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 118), mark62, mark118, template364, [
       (EN.Certificate.SharedKeys.v00863, maskMove0)]⟩,
     ⟨(blockIndex 62), (blockIndex 119), mark62, mark119, template365, [
       (EN.Certificate.SharedKeys.v04740, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), mark62, mark120, template365, [
       (EN.Certificate.SharedKeys.v04747, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), mark62, mark121, template366, [
       (EN.Certificate.SharedKeys.v04771, maskMove46)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), mark62, mark122, template366, [
       (EN.Certificate.SharedKeys.v04823, maskMove46)]⟩,
     ⟨(blockIndex 62), (blockIndex 123), mark62, mark123, template366, [
       (EN.Certificate.SharedKeys.v04803, maskMove46)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), mark62, mark124, template366, [
       (EN.Certificate.SharedKeys.v04803, maskMove47)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), mark62, mark125, template366, [
       (EN.Certificate.SharedKeys.v04835, maskMove46)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), mark62, mark126, template366, [
       (EN.Certificate.SharedKeys.v04841, maskMove46)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), mark62, mark127, template367, [
       (EN.Certificate.SharedKeys.v05003, maskMove49)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), mark62, mark128, template367, [
       (EN.Certificate.SharedKeys.v05052, maskMove48)]⟩] (by checked_rfl)

end Representatives7424

namespace Representatives7456


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 129), mark62, mark129, template367, [
      (EN.Certificate.SharedKeys.v05031, maskMove48)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), mark62, mark130, template367, [
       (EN.Certificate.SharedKeys.v05046, maskMove49)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), mark62, mark131, template367, [
       (EN.Certificate.SharedKeys.v05021, maskMove49)]⟩,
     ⟨(blockIndex 62), (blockIndex 132), mark62, mark132, template367, [
       (EN.Certificate.SharedKeys.v05057, maskMove49)]⟩,
     ⟨(blockIndex 62), (blockIndex 133), mark62, mark133, template368, [
       (EN.Certificate.SharedKeys.v05249, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 134), mark62, mark134, template368, [
       (EN.Certificate.SharedKeys.v05354, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 135), mark62, mark135, template368, [
       (EN.Certificate.SharedKeys.v05326, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 136), mark62, mark136, template368, [
       (EN.Certificate.SharedKeys.v05291, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 137), mark62, mark137, template368, [
       (EN.Certificate.SharedKeys.v05389, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 138), mark62, mark138, template368, [
       (EN.Certificate.SharedKeys.v05375, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 139), mark62, mark139, template368, [
       (EN.Certificate.SharedKeys.v05396, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 140), mark62, mark140, template369, [
       (EN.Certificate.SharedKeys.v05443, maskMove51)]⟩,
     ⟨(blockIndex 62), (blockIndex 141), mark62, mark141, template369, [
       (EN.Certificate.SharedKeys.v05460, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 142), mark62, mark142, template369, [
       (EN.Certificate.SharedKeys.v05436, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 143), mark62, mark143, template369, [
       (EN.Certificate.SharedKeys.v05479, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 144), mark62, mark144, template369, [
       (EN.Certificate.SharedKeys.v05472, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 145), mark62, mark145, template369, [
       (EN.Certificate.SharedKeys.v05486, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 146), mark62, mark146, template370, [
       (EN.Certificate.SharedKeys.v05575, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 147), mark62, mark147, template370, [
       (EN.Certificate.SharedKeys.v05638, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 148), mark62, mark148, template370, [
       (EN.Certificate.SharedKeys.v05610, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 149), mark62, mark149, template370, [
       (EN.Certificate.SharedKeys.v05533, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 150), mark62, mark150, template370, [
       (EN.Certificate.SharedKeys.v05680, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 151), mark62, mark151, template370, [
       (EN.Certificate.SharedKeys.v05659, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 152), mark62, mark152, template370, [
       (EN.Certificate.SharedKeys.v05673, maskMove53)]⟩,
     ⟨(blockIndex 62), (blockIndex 153), mark62, mark153, template371, [
       (EN.Certificate.SharedKeys.v06250, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 154), mark62, mark154, template371, [
       (EN.Certificate.SharedKeys.v06327, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 155), mark62, mark155, template371, [
       (EN.Certificate.SharedKeys.v06292, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 156), mark62, mark156, template371, [
       (EN.Certificate.SharedKeys.v06397, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 157), mark62, mark157, template371, [
       (EN.Certificate.SharedKeys.v06355, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 158), mark62, mark158, template371, [
       (EN.Certificate.SharedKeys.v06376, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 159), mark62, mark159, template371, [
       (EN.Certificate.SharedKeys.v06390, maskMove54)]⟩,
     ⟨(blockIndex 62), (blockIndex 160), mark62, mark160, template372, [
       (EN.Certificate.SharedKeys.v06502, maskMove55)]⟩] (by checked_rfl)

end Representatives7456

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7488


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 161), mark62, mark161, template372, [
      (EN.Certificate.SharedKeys.v06579, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 162), mark62, mark162, template372, [
       (EN.Certificate.SharedKeys.v06544, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 163), mark62, mark163, template372, [
       (EN.Certificate.SharedKeys.v06453, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 164), mark62, mark164, template372, [
       (EN.Certificate.SharedKeys.v06649, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 165), mark62, mark165, template372, [
       (EN.Certificate.SharedKeys.v06607, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 166), mark62, mark166, template372, [
       (EN.Certificate.SharedKeys.v06628, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 167), mark62, mark167, template372, [
       (EN.Certificate.SharedKeys.v06642, maskMove55)]⟩,
     ⟨(blockIndex 62), (blockIndex 168), mark62, mark168, template373, [
       (EN.Certificate.SharedKeys.v07032, maskMove57)]⟩,
     ⟨(blockIndex 62), (blockIndex 169), mark62, mark169, template373, [
       (EN.Certificate.SharedKeys.v07066, maskMove56)]⟩,
     ⟨(blockIndex 62), (blockIndex 170), mark62, mark170, template373, [
       (EN.Certificate.SharedKeys.v07065, maskMove57)]⟩,
     ⟨(blockIndex 62), (blockIndex 171), mark62, mark171, template373, [
       (EN.Certificate.SharedKeys.v07092, maskMove57)]⟩,
     ⟨(blockIndex 62), (blockIndex 172), mark62, mark172, template373, [
       (EN.Certificate.SharedKeys.v07086, maskMove56)]⟩,
     ⟨(blockIndex 62), (blockIndex 173), mark62, mark173, template373, [
       (EN.Certificate.SharedKeys.v07085, maskMove57)]⟩,
     ⟨(blockIndex 62), (blockIndex 174), mark62, mark174, template374, [
       (EN.Certificate.SharedKeys.v07150, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 175), mark62, mark175, template374, [
       (EN.Certificate.SharedKeys.v07184, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 176), mark62, mark176, template374, [
       (EN.Certificate.SharedKeys.v07183, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 177), mark62, mark177, template374, [
       (EN.Certificate.SharedKeys.v07124, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 178), mark62, mark178, template374, [
       (EN.Certificate.SharedKeys.v07210, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 179), mark62, mark179, template374, [
       (EN.Certificate.SharedKeys.v07204, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 180), mark62, mark180, template374, [
       (EN.Certificate.SharedKeys.v07203, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 181), mark62, mark181, template375, [
       (EN.Certificate.SharedKeys.v07433, maskMove61)]⟩,
     ⟨(blockIndex 62), (blockIndex 182), mark62, mark182, template375, [
       (EN.Certificate.SharedKeys.v07464, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 183), mark62, mark183, template375, [
       (EN.Certificate.SharedKeys.v07463, maskMove61)]⟩,
     ⟨(blockIndex 62), (blockIndex 184), mark62, mark184, template375, [
       (EN.Certificate.SharedKeys.v07470, maskMove61)]⟩,
     ⟨(blockIndex 62), (blockIndex 185), mark62, mark185, template375, [
       (EN.Certificate.SharedKeys.v07433, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 186), mark62, mark186, template375, [
       (EN.Certificate.SharedKeys.v07464, maskMove62)]⟩,
     ⟨(blockIndex 62), (blockIndex 187), mark62, mark187, template375, [
       (EN.Certificate.SharedKeys.v07463, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 188), mark62, mark188, template376, [
       (EN.Certificate.SharedKeys.v07523, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 189), mark62, mark189, template376, [
       (EN.Certificate.SharedKeys.v07554, maskMove64)]⟩,
     ⟨(blockIndex 62), (blockIndex 190), mark62, mark190, template376, [
       (EN.Certificate.SharedKeys.v07553, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 191), mark62, mark191, template376, [
       (EN.Certificate.SharedKeys.v07493, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 192), mark62, mark192, template376, [
       (EN.Certificate.SharedKeys.v07560, maskMove65)]⟩] (by checked_rfl)

end Representatives7488

namespace Representatives7520


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 193), mark62, mark193, template376, [
      (EN.Certificate.SharedKeys.v07523, maskMove67)]⟩,
     ⟨(blockIndex 62), (blockIndex 194), mark62, mark194, template376, [
       (EN.Certificate.SharedKeys.v07554, maskMove66)]⟩,
     ⟨(blockIndex 62), (blockIndex 195), mark62, mark195, template376, [
       (EN.Certificate.SharedKeys.v07553, maskMove67)]⟩,
     ⟨(blockIndex 62), (blockIndex 196), mark62, mark196, template377, [
       (EN.Certificate.SharedKeys.v07589, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 197), mark62, mark197, template377, [
       (EN.Certificate.SharedKeys.v07618, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 198), mark62, mark198, template377, [
       (EN.Certificate.SharedKeys.v07617, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 199), mark62, mark199, template377, [
       (EN.Certificate.SharedKeys.v07624, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 200), mark62, mark200, template377, [
       (EN.Certificate.SharedKeys.v07589, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 201), mark62, mark201, template377, [
       (EN.Certificate.SharedKeys.v07618, maskMove70)]⟩,
     ⟨(blockIndex 62), (blockIndex 202), mark62, mark202, template377, [
       (EN.Certificate.SharedKeys.v07617, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 203), mark62, mark203, template378, [
       (EN.Certificate.SharedKeys.v07673, maskMove73)]⟩,
     ⟨(blockIndex 62), (blockIndex 204), mark62, mark204, template378, [
       (EN.Certificate.SharedKeys.v07702, maskMove72)]⟩,
     ⟨(blockIndex 62), (blockIndex 205), mark62, mark205, template378, [
       (EN.Certificate.SharedKeys.v07701, maskMove73)]⟩,
     ⟨(blockIndex 62), (blockIndex 206), mark62, mark206, template378, [
       (EN.Certificate.SharedKeys.v07645, maskMove73)]⟩,
     ⟨(blockIndex 62), (blockIndex 207), mark62, mark207, template378, [
       (EN.Certificate.SharedKeys.v07708, maskMove73)]⟩,
     ⟨(blockIndex 62), (blockIndex 208), mark62, mark208, template378, [
       (EN.Certificate.SharedKeys.v07673, maskMove75)]⟩,
     ⟨(blockIndex 62), (blockIndex 209), mark62, mark209, template378, [
       (EN.Certificate.SharedKeys.v07702, maskMove74)]⟩,
     ⟨(blockIndex 62), (blockIndex 210), mark62, mark210, template378, [
       (EN.Certificate.SharedKeys.v07701, maskMove75)]⟩,
     ⟨(blockIndex 62), (blockIndex 211), mark62, mark211, template379, [
       (EN.Certificate.SharedKeys.v07836, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 212), mark62, mark212, template379, [
       (EN.Certificate.SharedKeys.v07856, maskMove76)]⟩,
     ⟨(blockIndex 62), (blockIndex 213), mark62, mark213, template379, [
       (EN.Certificate.SharedKeys.v07855, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 214), mark62, mark214, template379, [
       (EN.Certificate.SharedKeys.v07862, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 215), mark62, mark215, template379, [
       (EN.Certificate.SharedKeys.v07744, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 216), mark62, mark216, template379, [
       (EN.Certificate.SharedKeys.v07776, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 217), mark62, mark217, template379, [
       (EN.Certificate.SharedKeys.v07817, maskMove76)]⟩,
     ⟨(blockIndex 62), (blockIndex 218), mark62, mark218, template379, [
       (EN.Certificate.SharedKeys.v07816, maskMove77)]⟩,
     ⟨(blockIndex 62), (blockIndex 219), mark62, mark219, template380, [
       (EN.Certificate.SharedKeys.v08036, maskMove79)]⟩,
     ⟨(blockIndex 62), (blockIndex 220), mark62, mark220, template380, [
       (EN.Certificate.SharedKeys.v08056, maskMove78)]⟩,
     ⟨(blockIndex 62), (blockIndex 221), mark62, mark221, template380, [
       (EN.Certificate.SharedKeys.v08055, maskMove79)]⟩,
     ⟨(blockIndex 62), (blockIndex 222), mark62, mark222, template380, [
       (EN.Certificate.SharedKeys.v07906, maskMove79)]⟩,
     ⟨(blockIndex 62), (blockIndex 223), mark62, mark223, template380, [
       (EN.Certificate.SharedKeys.v08062, maskMove79)]⟩,
     ⟨(blockIndex 62), (blockIndex 224), mark62, mark224, template380, [
       (EN.Certificate.SharedKeys.v07944, maskMove79)]⟩] (by checked_rfl)

end Representatives7520

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7552


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 225), mark62, mark225, template380, [
      (EN.Certificate.SharedKeys.v07976, maskMove79)]⟩,
     ⟨(blockIndex 62), (blockIndex 226), mark62, mark226, template380, [
       (EN.Certificate.SharedKeys.v08017, maskMove78)]⟩,
     ⟨(blockIndex 62), (blockIndex 227), mark62, mark227, template380, [
       (EN.Certificate.SharedKeys.v08016, maskMove79)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), mark63, mark63, template381, [
       (EN.Certificate.SharedKeys.v16229, maskMove258), (EN.Certificate.SharedKeys.v21636,
       maskMove906)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), mark63, mark64, template381, [
       (EN.Certificate.SharedKeys.v16223, maskMove259), (EN.Certificate.SharedKeys.v21637,
       maskMove907)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), mark63, mark65, template383, [
       (EN.Certificate.SharedKeys.v16706, maskMove260), (EN.Certificate.SharedKeys.v21646,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), mark63, mark66, template383, [
       (EN.Certificate.SharedKeys.v16700, maskMove260), (EN.Certificate.SharedKeys.v21652,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), mark63, mark67, template383, [
       (EN.Certificate.SharedKeys.v16715, maskMove260), (EN.Certificate.SharedKeys.v21657,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), mark63, mark68, template383, [
       (EN.Certificate.SharedKeys.v16711, maskMove260), (EN.Certificate.SharedKeys.v21652,
       maskMove909)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), mark63, mark69, template383, [
       (EN.Certificate.SharedKeys.v16721, maskMove260), (EN.Certificate.SharedKeys.v21660,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 70), mark63, mark70, template383, [
       (EN.Certificate.SharedKeys.v16718, maskMove260), (EN.Certificate.SharedKeys.v21661,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), mark63, mark71, template384, [
       (EN.Certificate.SharedKeys.v16861, maskMove263), (EN.Certificate.SharedKeys.v21803,
       maskMove916)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), mark63, mark72, template384, [
       (EN.Certificate.SharedKeys.v16864, maskMove264), (EN.Certificate.SharedKeys.v21809,
       maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), mark63, mark73, template384, [
       (EN.Certificate.SharedKeys.v16873, maskMove263), (EN.Certificate.SharedKeys.v21814,
       maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), mark63, mark74, template384, [
       (EN.Certificate.SharedKeys.v16871, maskMove263), (EN.Certificate.SharedKeys.v21813,
       maskMove916)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), mark63, mark75, template384, [
       (EN.Certificate.SharedKeys.v16867, maskMove263), (EN.Certificate.SharedKeys.v21807,
       maskMove916)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), mark63, mark76, template384, [
       (EN.Certificate.SharedKeys.v16869, maskMove264), (EN.Certificate.SharedKeys.v21815,
       maskMove916)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), mark63, mark77, template385, [
       (EN.Certificate.SharedKeys.v17947, maskMove266), (EN.Certificate.SharedKeys.v21863,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 78), mark63, mark78, template385, [
       (EN.Certificate.SharedKeys.v17949, maskMove267), (EN.Certificate.SharedKeys.v21878,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 79), mark63, mark79, template385, [
       (EN.Certificate.SharedKeys.v17956, maskMove266), (EN.Certificate.SharedKeys.v21884,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 80), mark63, mark80, template385, [
       (EN.Certificate.SharedKeys.v17953, maskMove266), (EN.Certificate.SharedKeys.v21871,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 81), mark63, mark81, template385, [
       (EN.Certificate.SharedKeys.v17961, maskMove266), (EN.Certificate.SharedKeys.v21893,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 82), mark63, mark82, template385, [
       (EN.Certificate.SharedKeys.v17958, maskMove266), (EN.Certificate.SharedKeys.v21889,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 83), mark63, mark83, template385, [
       (EN.Certificate.SharedKeys.v17960, maskMove267), (EN.Certificate.SharedKeys.v21894,
       maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 84), mark63, mark84, template386, [
       (EN.Certificate.SharedKeys.v17984, maskMove274), (EN.Certificate.SharedKeys.v22156,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 85), mark63, mark85, template386, [
       (EN.Certificate.SharedKeys.v17978, maskMove275), (EN.Certificate.SharedKeys.v22149,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 86), mark63, mark86, template386, [
       (EN.Certificate.SharedKeys.v17988, maskMove274), (EN.Certificate.SharedKeys.v22162,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 87), mark63, mark87, template386, [
       (EN.Certificate.SharedKeys.v17989, maskMove275), (EN.Certificate.SharedKeys.v22171,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 88), mark63, mark88, template386, [
       (EN.Certificate.SharedKeys.v17990, maskMove274), (EN.Certificate.SharedKeys.v22167,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 89), mark63, mark89, template386, [
       (EN.Certificate.SharedKeys.v17983, maskMove275), (EN.Certificate.SharedKeys.v22172,
       maskMove928)]⟩,
     ⟨(blockIndex 63), (blockIndex 90), mark63, mark90, template387, [
       (EN.Certificate.SharedKeys.v18103, maskMove277), (EN.Certificate.SharedKeys.v22246,
       maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 91), mark63, mark91, template387, [
       (EN.Certificate.SharedKeys.v18090, maskMove277), (EN.Certificate.SharedKeys.v22239,
       maskMove931)]⟩] (by checked_rfl)

end Representatives7552

namespace Representatives7584


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 92), mark63, mark92, template387, [
      (EN.Certificate.SharedKeys.v18108, maskMove277), (EN.Certificate.SharedKeys.v22252,
      maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 93), mark63, mark93, template387, [
       (EN.Certificate.SharedKeys.v18097, maskMove277), (EN.Certificate.SharedKeys.v22231,
       maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 94), mark63, mark94, template387, [
       (EN.Certificate.SharedKeys.v18118, maskMove277), (EN.Certificate.SharedKeys.v22261,
       maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 95), mark63, mark95, template387, [
       (EN.Certificate.SharedKeys.v18117, maskMove277), (EN.Certificate.SharedKeys.v22257,
       maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 96), mark63, mark96, template387, [
       (EN.Certificate.SharedKeys.v18112, maskMove277), (EN.Certificate.SharedKeys.v22262,
       maskMove931)]⟩,
     ⟨(blockIndex 63), (blockIndex 97), mark63, mark97, template388, [
       (EN.Certificate.SharedKeys.v21812, maskMove287), (EN.Certificate.SharedKeys.v24219,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 98), mark63, mark98, template388, [
       (EN.Certificate.SharedKeys.v21805, maskMove288), (EN.Certificate.SharedKeys.v24220,
       maskMove939)]⟩,
     ⟨(blockIndex 63), (blockIndex 99), mark63, mark99, template388, [
       (EN.Certificate.SharedKeys.v21817, maskMove287), (EN.Certificate.SharedKeys.v24224,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 100), mark63, mark100, template388, [
       (EN.Certificate.SharedKeys.v21820, maskMove288), (EN.Certificate.SharedKeys.v24235,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 101), mark63, mark101, template388, [
       (EN.Certificate.SharedKeys.v21819, maskMove288), (EN.Certificate.SharedKeys.v24229,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), mark63, mark102, template388, [
       (EN.Certificate.SharedKeys.v21821, maskMove287), (EN.Certificate.SharedKeys.v24234,
       maskMove939)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), mark63, mark103, template388, [
       (EN.Certificate.SharedKeys.v21811, maskMove288), (EN.Certificate.SharedKeys.v24230,
       maskMove939)]⟩,
     ⟨(blockIndex 63), (blockIndex 104), mark63, mark104, template389, [
       (EN.Certificate.SharedKeys.v21881, maskMove290), (EN.Certificate.SharedKeys.v24250,
       maskMove942)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), mark63, mark105, template389, [
       (EN.Certificate.SharedKeys.v21866, maskMove290), (EN.Certificate.SharedKeys.v24251,
       maskMove943)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), mark63, mark106, template389, [
       (EN.Certificate.SharedKeys.v21887, maskMove290), (EN.Certificate.SharedKeys.v24255,
       maskMove942)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), mark63, mark107, template389, [
       (EN.Certificate.SharedKeys.v21874, maskMove290), (EN.Certificate.SharedKeys.v24242,
       maskMove942)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), mark63, mark108, template389, [
       (EN.Certificate.SharedKeys.v21902, maskMove290), (EN.Certificate.SharedKeys.v24266,
       maskMove942)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), mark63, mark109, template389, [
       (EN.Certificate.SharedKeys.v21899, maskMove290), (EN.Certificate.SharedKeys.v24260,
       maskMove942)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), mark63, mark110, template389, [
       (EN.Certificate.SharedKeys.v21901, maskMove290), (EN.Certificate.SharedKeys.v24265,
       maskMove943)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), mark63, mark111, template389, [
       (EN.Certificate.SharedKeys.v21892, maskMove290), (EN.Certificate.SharedKeys.v24261,
       maskMove943)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), mark63, mark119, template390, [
       (EN.Certificate.SharedKeys.v17922, maskMove385), (EN.Certificate.SharedKeys.v24479,
       maskMove1028)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), mark63, mark120, template390, [
       (EN.Certificate.SharedKeys.v17923, maskMove386), (EN.Certificate.SharedKeys.v24478,
       maskMove1027)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), mark63, mark121, template392, [
       (EN.Certificate.SharedKeys.v21753, maskMove391), (EN.Certificate.SharedKeys.v24494,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), mark63, mark122, template392, [
       (EN.Certificate.SharedKeys.v21755, maskMove393), (EN.Certificate.SharedKeys.v24500,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), mark63, mark123, template392, [
       (EN.Certificate.SharedKeys.v21760, maskMove391), (EN.Certificate.SharedKeys.v24505,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), mark63, mark124, template392, [
       (EN.Certificate.SharedKeys.v21760, maskMove392), (EN.Certificate.SharedKeys.v24487,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), mark63, mark125, template392, [
       (EN.Certificate.SharedKeys.v21758, maskMove391), (EN.Certificate.SharedKeys.v24515,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), mark63, mark126, template392, [
       (EN.Certificate.SharedKeys.v21761, maskMove391), (EN.Certificate.SharedKeys.v24512,
       maskMove1029)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), mark63, mark127, template393, [
       (EN.Certificate.SharedKeys.v18057, maskMove401), (EN.Certificate.SharedKeys.v24633,
       maskMove1032)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), mark63, mark128, template393, [
       (EN.Certificate.SharedKeys.v18069, maskMove401), (EN.Certificate.SharedKeys.v24639,
       maskMove1032)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), mark63, mark129, template393, [
       (EN.Certificate.SharedKeys.v18071, maskMove401), (EN.Certificate.SharedKeys.v24643,
       maskMove1032)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), mark63, mark130, template393, [
       (EN.Certificate.SharedKeys.v18068, maskMove401), (EN.Certificate.SharedKeys.v24645,
       maskMove1032)]⟩] (by checked_rfl)

end Representatives7584

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7616


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 131), mark63, mark131, template393, [
      (EN.Certificate.SharedKeys.v18063, maskMove401), (EN.Certificate.SharedKeys.v24633,
      maskMove1033)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), mark63, mark132, template393, [
       (EN.Certificate.SharedKeys.v18072, maskMove401), (EN.Certificate.SharedKeys.v24643,
       maskMove1033)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), mark63, mark133, template394, [
       (EN.Certificate.SharedKeys.v21824, maskMove404), (EN.Certificate.SharedKeys.v24660,
       maskMove1035)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), mark63, mark134, template394, [
       (EN.Certificate.SharedKeys.v21838, maskMove404), (EN.Certificate.SharedKeys.v24666,
       maskMove1035)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), mark63, mark135, template394, [
       (EN.Certificate.SharedKeys.v21841, maskMove404), (EN.Certificate.SharedKeys.v24670,
       maskMove1035)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), mark63, mark136, template394, [
       (EN.Certificate.SharedKeys.v21840, maskMove404), (EN.Certificate.SharedKeys.v24652,
       maskMove1035)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), mark63, mark137, template394, [
       (EN.Certificate.SharedKeys.v21837, maskMove404), (EN.Certificate.SharedKeys.v24672,
       maskMove1035)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), mark63, mark138, template394, [
       (EN.Certificate.SharedKeys.v21831, maskMove404), (EN.Certificate.SharedKeys.v24660,
       maskMove1036)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), mark63, mark139, template394, [
       (EN.Certificate.SharedKeys.v21842, maskMove404), (EN.Certificate.SharedKeys.v24670,
       maskMove1036)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), mark63, mark140, template395, [
       (EN.Certificate.SharedKeys.v24471, maskMove412), (EN.Certificate.SharedKeys.v24863,
       maskMove1043)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), mark63, mark141, template395, [
       (EN.Certificate.SharedKeys.v24465, maskMove413), (EN.Certificate.SharedKeys.v24862,
       maskMove1044)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), mark63, mark142, template395, [
       (EN.Certificate.SharedKeys.v24470, maskMove413), (EN.Certificate.SharedKeys.v24866,
       maskMove1044)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), mark63, mark143, template395, [
       (EN.Certificate.SharedKeys.v24476, maskMove413), (EN.Certificate.SharedKeys.v24867,
       maskMove1044)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), mark63, mark144, template395, [
       (EN.Certificate.SharedKeys.v24474, maskMove413), (EN.Certificate.SharedKeys.v24863,
       maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), mark63, mark145, template395, [
       (EN.Certificate.SharedKeys.v24477, maskMove413), (EN.Certificate.SharedKeys.v24866,
       maskMove1045)]⟩,
     ⟨(blockIndex 63), (blockIndex 146), mark63, mark146, template396, [
       (EN.Certificate.SharedKeys.v24499, maskMove418), (EN.Certificate.SharedKeys.v24880,
       maskMove1048)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), mark63, mark147, template396, [
       (EN.Certificate.SharedKeys.v24493, maskMove418), (EN.Certificate.SharedKeys.v24879,
       maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), mark63, mark148, template396, [
       (EN.Certificate.SharedKeys.v24504, maskMove418), (EN.Certificate.SharedKeys.v24883,
       maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), mark63, mark149, template396, [
       (EN.Certificate.SharedKeys.v24486, maskMove418), (EN.Certificate.SharedKeys.v24872,
       maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), mark63, mark150, template396, [
       (EN.Certificate.SharedKeys.v24513, maskMove418), (EN.Certificate.SharedKeys.v24884,
       maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), mark63, mark151, template396, [
       (EN.Certificate.SharedKeys.v24508, maskMove418), (EN.Certificate.SharedKeys.v24880,
       maskMove1051)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), mark63, mark152, template396, [
       (EN.Certificate.SharedKeys.v24511, maskMove418), (EN.Certificate.SharedKeys.v24883,
       maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 153), mark63, mark153, template397, [
       (EN.Certificate.SharedKeys.v24704, maskMove426), (EN.Certificate.SharedKeys.v24919,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 154), mark63, mark154, template397, [
       (EN.Certificate.SharedKeys.v24700, maskMove426), (EN.Certificate.SharedKeys.v24923,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), mark63, mark155, template397, [
       (EN.Certificate.SharedKeys.v24707, maskMove426), (EN.Certificate.SharedKeys.v24926,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), mark63, mark156, template397, [
       (EN.Certificate.SharedKeys.v24710, maskMove426), (EN.Certificate.SharedKeys.v24928,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 157), mark63, mark157, template397, [
       (EN.Certificate.SharedKeys.v24682, maskMove426), (EN.Certificate.SharedKeys.v24893,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), mark63, mark158, template397, [
       (EN.Certificate.SharedKeys.v24689, maskMove426), (EN.Certificate.SharedKeys.v24908,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), mark63, mark159, template397, [
       (EN.Certificate.SharedKeys.v24695, maskMove426), (EN.Certificate.SharedKeys.v24914,
       maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), mark63, mark160, template398, [
       (EN.Certificate.SharedKeys.v24749, maskMove429), (EN.Certificate.SharedKeys.v24974,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), mark63, mark161, template398, [
       (EN.Certificate.SharedKeys.v24745, maskMove429), (EN.Certificate.SharedKeys.v24978,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), mark63, mark162, template398, [
       (EN.Certificate.SharedKeys.v24752, maskMove429), (EN.Certificate.SharedKeys.v24981,
       maskMove1062)]⟩] (by checked_rfl)

end Representatives7616

namespace Representatives7648


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 163), mark63, mark163, template398, [
      (EN.Certificate.SharedKeys.v24719, maskMove429), (EN.Certificate.SharedKeys.v24939,
      maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), mark63, mark164, template398, [
       (EN.Certificate.SharedKeys.v24755, maskMove429), (EN.Certificate.SharedKeys.v24983,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 165), mark63, mark165, template398, [
       (EN.Certificate.SharedKeys.v24727, maskMove429), (EN.Certificate.SharedKeys.v24948,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 166), mark63, mark166, template398, [
       (EN.Certificate.SharedKeys.v24734, maskMove429), (EN.Certificate.SharedKeys.v24963,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 167), mark63, mark167, template398, [
       (EN.Certificate.SharedKeys.v24740, maskMove429), (EN.Certificate.SharedKeys.v24969,
       maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 168), mark63, mark168, template399, [
       (EN.Certificate.SharedKeys.v18074, maskMove553), (EN.Certificate.SharedKeys.v24699,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 169), mark63, mark169, template399, [
       (EN.Certificate.SharedKeys.v18059, maskMove553), (EN.Certificate.SharedKeys.v24703,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 170), mark63, mark170, template399, [
       (EN.Certificate.SharedKeys.v18078, maskMove553), (EN.Certificate.SharedKeys.v24706,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 171), mark63, mark171, template399, [
       (EN.Certificate.SharedKeys.v18077, maskMove553), (EN.Certificate.SharedKeys.v24708,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 172), mark63, mark172, template399, [
       (EN.Certificate.SharedKeys.v18065, maskMove553), (EN.Certificate.SharedKeys.v24681,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 173), mark63, mark173, template399, [
       (EN.Certificate.SharedKeys.v18079, maskMove553), (EN.Certificate.SharedKeys.v24694,
       maskMove1237)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), mark63, mark174, template400, [
       (EN.Certificate.SharedKeys.v21844, maskMove555), (EN.Certificate.SharedKeys.v24744,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 175), mark63, mark175, template400, [
       (EN.Certificate.SharedKeys.v21826, maskMove555), (EN.Certificate.SharedKeys.v24748,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), mark63, mark176, template400, [
       (EN.Certificate.SharedKeys.v21850, maskMove555), (EN.Certificate.SharedKeys.v24751,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 177), mark63, mark177, template400, [
       (EN.Certificate.SharedKeys.v21849, maskMove555), (EN.Certificate.SharedKeys.v24718,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 178), mark63, mark178, template400, [
       (EN.Certificate.SharedKeys.v21848, maskMove555), (EN.Certificate.SharedKeys.v24753,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), mark63, mark179, template400, [
       (EN.Certificate.SharedKeys.v21833, maskMove555), (EN.Certificate.SharedKeys.v24726,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), mark63, mark180, template400, [
       (EN.Certificate.SharedKeys.v21851, maskMove555), (EN.Certificate.SharedKeys.v24739,
       maskMove1240)]⟩,
     ⟨(blockIndex 63), (blockIndex 181), mark63, mark181, template401, [
       (EN.Certificate.SharedKeys.v18831, maskMove562), (EN.Certificate.SharedKeys.v24789,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), mark63, mark182, template401, [
       (EN.Certificate.SharedKeys.v18834, maskMove563), (EN.Certificate.SharedKeys.v24793,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), mark63, mark183, template401, [
       (EN.Certificate.SharedKeys.v18839, maskMove562), (EN.Certificate.SharedKeys.v24796,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), mark63, mark184, template401, [
       (EN.Certificate.SharedKeys.v18837, maskMove562), (EN.Certificate.SharedKeys.v24798,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), mark63, mark185, template401, [
       (EN.Certificate.SharedKeys.v18831, maskMove564), (EN.Certificate.SharedKeys.v24763,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 186), mark63, mark186, template401, [
       (EN.Certificate.SharedKeys.v18834, maskMove565), (EN.Certificate.SharedKeys.v24771,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), mark63, mark187, template401, [
       (EN.Certificate.SharedKeys.v18839, maskMove564), (EN.Certificate.SharedKeys.v24784,
       maskMove1247)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), mark63, mark188, template402, [
       (EN.Certificate.SharedKeys.v22485, maskMove567), (EN.Certificate.SharedKeys.v24844,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), mark63, mark189, template402, [
       (EN.Certificate.SharedKeys.v22488, maskMove568), (EN.Certificate.SharedKeys.v24848,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 190), mark63, mark190, template402, [
       (EN.Certificate.SharedKeys.v22495, maskMove567), (EN.Certificate.SharedKeys.v24851,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), mark63, mark191, template402, [
       (EN.Certificate.SharedKeys.v22494, maskMove567), (EN.Certificate.SharedKeys.v24809,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), mark63, mark192, template402, [
       (EN.Certificate.SharedKeys.v22492, maskMove567), (EN.Certificate.SharedKeys.v24853,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), mark63, mark193, template402, [
       (EN.Certificate.SharedKeys.v22485, maskMove569), (EN.Certificate.SharedKeys.v24818,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), mark63, mark194, template402, [
       (EN.Certificate.SharedKeys.v22488, maskMove570), (EN.Certificate.SharedKeys.v24826,
       maskMove1252)]⟩] (by checked_rfl)

end Representatives7648

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7680


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 195), mark63, mark195, template402, [
      (EN.Certificate.SharedKeys.v22495, maskMove569), (EN.Certificate.SharedKeys.v24839,
      maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), mark63, mark196, template403, [
       (EN.Certificate.SharedKeys.v24640, maskMove605), (EN.Certificate.SharedKeys.v24924,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), mark63, mark197, template403, [
       (EN.Certificate.SharedKeys.v24634, maskMove605), (EN.Certificate.SharedKeys.v24920,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), mark63, mark198, template403, [
       (EN.Certificate.SharedKeys.v24644, maskMove605), (EN.Certificate.SharedKeys.v24927,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), mark63, mark199, template403, [
       (EN.Certificate.SharedKeys.v24647, maskMove605), (EN.Certificate.SharedKeys.v24930,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 200), mark63, mark200, template403, [
       (EN.Certificate.SharedKeys.v24640, maskMove606), (EN.Certificate.SharedKeys.v24902,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), mark63, mark201, template403, [
       (EN.Certificate.SharedKeys.v24634, maskMove606), (EN.Certificate.SharedKeys.v24894,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 202), mark63, mark202, template403, [
       (EN.Certificate.SharedKeys.v24644, maskMove606), (EN.Certificate.SharedKeys.v24915,
       maskMove1283)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), mark63, mark203, template404, [
       (EN.Certificate.SharedKeys.v24667, maskMove608), (EN.Certificate.SharedKeys.v24979,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), mark63, mark204, template404, [
       (EN.Certificate.SharedKeys.v24661, maskMove608), (EN.Certificate.SharedKeys.v24975,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), mark63, mark205, template404, [
       (EN.Certificate.SharedKeys.v24671, maskMove608), (EN.Certificate.SharedKeys.v24982,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), mark63, mark206, template404, [
       (EN.Certificate.SharedKeys.v24653, maskMove608), (EN.Certificate.SharedKeys.v24940,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), mark63, mark207, template404, [
       (EN.Certificate.SharedKeys.v24674, maskMove608), (EN.Certificate.SharedKeys.v24985,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), mark63, mark208, template404, [
       (EN.Certificate.SharedKeys.v24667, maskMove609), (EN.Certificate.SharedKeys.v24957,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), mark63, mark209, template404, [
       (EN.Certificate.SharedKeys.v24661, maskMove609), (EN.Certificate.SharedKeys.v24949,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), mark63, mark210, template404, [
       (EN.Certificate.SharedKeys.v24671, maskMove609), (EN.Certificate.SharedKeys.v24970,
       maskMove1287)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), mark63, mark211, template405, [
       (EN.Certificate.SharedKeys.v24794, maskMove616), (EN.Certificate.SharedKeys.v25011,
       maskMove1296)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), mark63, mark212, template405, [
       (EN.Certificate.SharedKeys.v24790, maskMove616), (EN.Certificate.SharedKeys.v25012,
       maskMove1297)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), mark63, mark213, template405, [
       (EN.Certificate.SharedKeys.v24797, maskMove616), (EN.Certificate.SharedKeys.v25014,
       maskMove1296)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), mark63, mark214, template405, [
       (EN.Certificate.SharedKeys.v24800, maskMove616), (EN.Certificate.SharedKeys.v25015,
       maskMove1296)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), mark63, mark215, template405, [
       (EN.Certificate.SharedKeys.v24772, maskMove616), (EN.Certificate.SharedKeys.v24994,
       maskMove1296)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), mark63, mark216, template405, [
       (EN.Certificate.SharedKeys.v24779, maskMove616), (EN.Certificate.SharedKeys.v25003,
       maskMove1297)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), mark63, mark217, template405, [
       (EN.Certificate.SharedKeys.v24764, maskMove616), (EN.Certificate.SharedKeys.v24995,
       maskMove1297)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), mark63, mark218, template405, [
       (EN.Certificate.SharedKeys.v24785, maskMove616), (EN.Certificate.SharedKeys.v25007,
       maskMove1296)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), mark63, mark219, template406, [
       (EN.Certificate.SharedKeys.v24849, maskMove619), (EN.Certificate.SharedKeys.v25049,
       maskMove1300)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), mark63, mark220, template406, [
       (EN.Certificate.SharedKeys.v24845, maskMove619), (EN.Certificate.SharedKeys.v25050,
       maskMove1301)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), mark63, mark221, template406, [
       (EN.Certificate.SharedKeys.v24852, maskMove619), (EN.Certificate.SharedKeys.v25052,
       maskMove1300)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), mark63, mark222, template406, [
       (EN.Certificate.SharedKeys.v24810, maskMove619), (EN.Certificate.SharedKeys.v25023,
       maskMove1300)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), mark63, mark223, template406, [
       (EN.Certificate.SharedKeys.v24855, maskMove619), (EN.Certificate.SharedKeys.v25053,
       maskMove1300)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), mark63, mark224, template406, [
       (EN.Certificate.SharedKeys.v24827, maskMove619), (EN.Certificate.SharedKeys.v25032,
       maskMove1300)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), mark63, mark225, template406, [
       (EN.Certificate.SharedKeys.v24834, maskMove619), (EN.Certificate.SharedKeys.v25041,
       maskMove1301)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), mark63, mark226, template406, [
       (EN.Certificate.SharedKeys.v24819, maskMove619), (EN.Certificate.SharedKeys.v25033,
       maskMove1301)]⟩] (by checked_rfl)

end Representatives7680

namespace Representatives7712


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 227), mark63, mark227, template406, [
      (EN.Certificate.SharedKeys.v24840, maskMove619), (EN.Certificate.SharedKeys.v25045,
      maskMove1300)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), mark64, mark64, template381, [
       (EN.Certificate.SharedKeys.v16220, maskMove258), (EN.Certificate.SharedKeys.v21640,
       maskMove906)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), mark64, mark65, template383, [
       (EN.Certificate.SharedKeys.v16705, maskMove260), (EN.Certificate.SharedKeys.v21648,
       maskMove908)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), mark64, mark66, template383, [
       (EN.Certificate.SharedKeys.v16699, maskMove260), (EN.Certificate.SharedKeys.v21654,
       maskMove908)]⟩,
     ⟨(blockIndex 64), (blockIndex 67), mark64, mark67, template383, [
       (EN.Certificate.SharedKeys.v16714, maskMove260), (EN.Certificate.SharedKeys.v21659,
       maskMove908)]⟩,
     ⟨(blockIndex 64), (blockIndex 68), mark64, mark68, template383, [
       (EN.Certificate.SharedKeys.v16710, maskMove260), (EN.Certificate.SharedKeys.v21655,
       maskMove909)]⟩,
     ⟨(blockIndex 64), (blockIndex 69), mark64, mark69, template383, [
       (EN.Certificate.SharedKeys.v16720, maskMove260), (EN.Certificate.SharedKeys.v21662,
       maskMove908)]⟩,
     ⟨(blockIndex 64), (blockIndex 70), mark64, mark70, template383, [
       (EN.Certificate.SharedKeys.v16717, maskMove260), (EN.Certificate.SharedKeys.v21664,
       maskMove908)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), mark64, mark71, template384, [
       (EN.Certificate.SharedKeys.v16864, maskMove263), (EN.Certificate.SharedKeys.v21805,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), mark64, mark72, template384, [
       (EN.Certificate.SharedKeys.v16861, maskMove264), (EN.Certificate.SharedKeys.v21812,
       maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), mark64, mark73, template384, [
       (EN.Certificate.SharedKeys.v16873, maskMove264), (EN.Certificate.SharedKeys.v21817,
       maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 74), mark64, mark74, template384, [
       (EN.Certificate.SharedKeys.v16872, maskMove263), (EN.Certificate.SharedKeys.v21816,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), mark64, mark75, template384, [
       (EN.Certificate.SharedKeys.v16869, maskMove263), (EN.Certificate.SharedKeys.v21811,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 76), mark64, mark76, template384, [
       (EN.Certificate.SharedKeys.v16867, maskMove264), (EN.Certificate.SharedKeys.v21819,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 77), mark64, mark77, template385, [
       (EN.Certificate.SharedKeys.v17949, maskMove266), (EN.Certificate.SharedKeys.v21866,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 78), mark64, mark78, template385, [
       (EN.Certificate.SharedKeys.v17947, maskMove267), (EN.Certificate.SharedKeys.v21881,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 79), mark64, mark79, template385, [
       (EN.Certificate.SharedKeys.v17956, maskMove267), (EN.Certificate.SharedKeys.v21887,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 80), mark64, mark80, template385, [
       (EN.Certificate.SharedKeys.v17953, maskMove267), (EN.Certificate.SharedKeys.v21874,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 81), mark64, mark81, template385, [
       (EN.Certificate.SharedKeys.v17962, maskMove266), (EN.Certificate.SharedKeys.v21896,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 82), mark64, mark82, template385, [
       (EN.Certificate.SharedKeys.v17960, maskMove266), (EN.Certificate.SharedKeys.v21892,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 83), mark64, mark83, template385, [
       (EN.Certificate.SharedKeys.v17958, maskMove267), (EN.Certificate.SharedKeys.v21899,
       maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 84), mark64, mark84, template386, [
       (EN.Certificate.SharedKeys.v17982, maskMove274), (EN.Certificate.SharedKeys.v22159,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 85), mark64, mark85, template386, [
       (EN.Certificate.SharedKeys.v17977, maskMove275), (EN.Certificate.SharedKeys.v22152,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 86), mark64, mark86, template386, [
       (EN.Certificate.SharedKeys.v17986, maskMove274), (EN.Certificate.SharedKeys.v22165,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 87), mark64, mark87, template386, [
       (EN.Certificate.SharedKeys.v17987, maskMove275), (EN.Certificate.SharedKeys.v22174,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 88), mark64, mark88, template386, [
       (EN.Certificate.SharedKeys.v17988, maskMove275), (EN.Certificate.SharedKeys.v22170,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 89), mark64, mark89, template386, [
       (EN.Certificate.SharedKeys.v17980, maskMove275), (EN.Certificate.SharedKeys.v22177,
       maskMove928)]⟩,
     ⟨(blockIndex 64), (blockIndex 90), mark64, mark90, template387, [
       (EN.Certificate.SharedKeys.v18101, maskMove277), (EN.Certificate.SharedKeys.v22249,
       maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 91), mark64, mark91, template387, [
       (EN.Certificate.SharedKeys.v18088, maskMove277), (EN.Certificate.SharedKeys.v22242,
       maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 92), mark64, mark92, template387, [
       (EN.Certificate.SharedKeys.v18106, maskMove277), (EN.Certificate.SharedKeys.v22255,
       maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 93), mark64, mark93, template387, [
       (EN.Certificate.SharedKeys.v18095, maskMove277), (EN.Certificate.SharedKeys.v22234,
       maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 94), mark64, mark94, template387, [
       (EN.Certificate.SharedKeys.v18115, maskMove277), (EN.Certificate.SharedKeys.v22264,
       maskMove931)]⟩] (by checked_rfl)

end Representatives7712

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock313.B0023 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7744


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 95), mark64, mark95, template387, [
      (EN.Certificate.SharedKeys.v18114, maskMove277), (EN.Certificate.SharedKeys.v22260,
      maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 96), mark64, mark96, template387, [
       (EN.Certificate.SharedKeys.v18110, maskMove277), (EN.Certificate.SharedKeys.v22267,
       maskMove931)]⟩,
     ⟨(blockIndex 64), (blockIndex 97), mark64, mark97, template388, [
       (EN.Certificate.SharedKeys.v21809, maskMove287), (EN.Certificate.SharedKeys.v24220,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 98), mark64, mark98, template388, [
       (EN.Certificate.SharedKeys.v21803, maskMove288), (EN.Certificate.SharedKeys.v24219,
       maskMove939)]⟩,
     ⟨(blockIndex 64), (blockIndex 99), mark64, mark99, template388, [
       (EN.Certificate.SharedKeys.v21814, maskMove287), (EN.Certificate.SharedKeys.v24224,
       maskMove939)]⟩,
     ⟨(blockIndex 64), (blockIndex 100), mark64, mark100, template388, [
       (EN.Certificate.SharedKeys.v21816, maskMove288), (EN.Certificate.SharedKeys.v24236,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 101), mark64, mark101, template388, [
       (EN.Certificate.SharedKeys.v21815, maskMove288), (EN.Certificate.SharedKeys.v24230,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 102), mark64, mark102, template388, [
       (EN.Certificate.SharedKeys.v21817, maskMove288), (EN.Certificate.SharedKeys.v24233,
       maskMove939)]⟩,
     ⟨(blockIndex 64), (blockIndex 103), mark64, mark103, template388, [
       (EN.Certificate.SharedKeys.v21807, maskMove288), (EN.Certificate.SharedKeys.v24229,
       maskMove939)]⟩,
     ⟨(blockIndex 64), (blockIndex 104), mark64, mark104, template389, [
       (EN.Certificate.SharedKeys.v21878, maskMove290), (EN.Certificate.SharedKeys.v24251,
       maskMove942)]⟩,
     ⟨(blockIndex 64), (blockIndex 105), mark64, mark105, template389, [
       (EN.Certificate.SharedKeys.v21863, maskMove290), (EN.Certificate.SharedKeys.v24250,
       maskMove943)]⟩,
     ⟨(blockIndex 64), (blockIndex 106), mark64, mark106, template389, [
       (EN.Certificate.SharedKeys.v21884, maskMove290), (EN.Certificate.SharedKeys.v24255,
       maskMove943)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), mark64, mark107, template389, [
       (EN.Certificate.SharedKeys.v21871, maskMove290), (EN.Certificate.SharedKeys.v24242,
       maskMove943)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), mark64, mark108, template389, [
       (EN.Certificate.SharedKeys.v21896, maskMove290), (EN.Certificate.SharedKeys.v24267,
       maskMove942)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), mark64, mark109, template389, [
       (EN.Certificate.SharedKeys.v21894, maskMove290), (EN.Certificate.SharedKeys.v24261,
       maskMove942)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), mark64, mark110, template389, [
       (EN.Certificate.SharedKeys.v21895, maskMove290), (EN.Certificate.SharedKeys.v24264,
       maskMove943)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), mark64, mark111, template389, [
       (EN.Certificate.SharedKeys.v21889, maskMove290), (EN.Certificate.SharedKeys.v24260,
       maskMove943)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), mark64, mark120, template390, [
       (EN.Certificate.SharedKeys.v17923, maskMove390), (EN.Certificate.SharedKeys.v24477,
       maskMove1028)]⟩,
     ⟨(blockIndex 64), (blockIndex 121), mark64, mark121, template392, [
       (EN.Certificate.SharedKeys.v21755, maskMove391), (EN.Certificate.SharedKeys.v24493,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 122), mark64, mark122, template392, [
       (EN.Certificate.SharedKeys.v21753, maskMove393), (EN.Certificate.SharedKeys.v24499,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), mark64, mark123, template392, [
       (EN.Certificate.SharedKeys.v21760, maskMove393), (EN.Certificate.SharedKeys.v24504,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 124), mark64, mark124, template392, [
       (EN.Certificate.SharedKeys.v21760, maskMove394), (EN.Certificate.SharedKeys.v24486,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 125), mark64, mark125, template392, [
       (EN.Certificate.SharedKeys.v21759, maskMove391), (EN.Certificate.SharedKeys.v24514,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), mark64, mark126, template392, [
       (EN.Certificate.SharedKeys.v21761, maskMove393), (EN.Certificate.SharedKeys.v24511,
       maskMove1029)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), mark64, mark127, template393, [
       (EN.Certificate.SharedKeys.v18059, maskMove401), (EN.Certificate.SharedKeys.v24634,
       maskMove1032)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), mark64, mark128, template393, [
       (EN.Certificate.SharedKeys.v18074, maskMove401), (EN.Certificate.SharedKeys.v24640,
       maskMove1032)]⟩,
     ⟨(blockIndex 64), (blockIndex 129), mark64, mark129, template393, [
       (EN.Certificate.SharedKeys.v18078, maskMove401), (EN.Certificate.SharedKeys.v24644,
       maskMove1032)]⟩,
     ⟨(blockIndex 64), (blockIndex 130), mark64, mark130, template393, [
       (EN.Certificate.SharedKeys.v18070, maskMove401), (EN.Certificate.SharedKeys.v24646,
       maskMove1032)]⟩,
     ⟨(blockIndex 64), (blockIndex 131), mark64, mark131, template393, [
       (EN.Certificate.SharedKeys.v18065, maskMove401), (EN.Certificate.SharedKeys.v24634,
       maskMove1033)]⟩,
     ⟨(blockIndex 64), (blockIndex 132), mark64, mark132, template393, [
       (EN.Certificate.SharedKeys.v18079, maskMove401), (EN.Certificate.SharedKeys.v24644,
       maskMove1033)]⟩,
     ⟨(blockIndex 64), (blockIndex 133), mark64, mark133, template394, [
       (EN.Certificate.SharedKeys.v21826, maskMove404), (EN.Certificate.SharedKeys.v24661,
       maskMove1035)]⟩,
     ⟨(blockIndex 64), (blockIndex 134), mark64, mark134, template394, [
       (EN.Certificate.SharedKeys.v21844, maskMove404), (EN.Certificate.SharedKeys.v24667,
       maskMove1035)]⟩] (by checked_rfl)

end Representatives7744

namespace Representatives7776


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 135), mark64, mark135, template394, [
      (EN.Certificate.SharedKeys.v21850, maskMove404), (EN.Certificate.SharedKeys.v24671,
      maskMove1035)]⟩,
     ⟨(blockIndex 64), (blockIndex 136), mark64, mark136, template394, [
       (EN.Certificate.SharedKeys.v21849, maskMove404), (EN.Certificate.SharedKeys.v24653,
       maskMove1035)]⟩,
     ⟨(blockIndex 64), (blockIndex 137), mark64, mark137, template394, [
       (EN.Certificate.SharedKeys.v21839, maskMove404), (EN.Certificate.SharedKeys.v24673,
       maskMove1035)]⟩,
     ⟨(blockIndex 64), (blockIndex 138), mark64, mark138, template394, [
       (EN.Certificate.SharedKeys.v21833, maskMove404), (EN.Certificate.SharedKeys.v24661,
       maskMove1036)]⟩,
     ⟨(blockIndex 64), (blockIndex 139), mark64, mark139, template394, [
       (EN.Certificate.SharedKeys.v21851, maskMove404), (EN.Certificate.SharedKeys.v24671,
       maskMove1036)]⟩,
     ⟨(blockIndex 64), (blockIndex 140), mark64, mark140, template395, [
       (EN.Certificate.SharedKeys.v24472, maskMove412), (EN.Certificate.SharedKeys.v24862,
       maskMove1043)]⟩,
     ⟨(blockIndex 64), (blockIndex 141), mark64, mark141, template395, [
       (EN.Certificate.SharedKeys.v24466, maskMove413), (EN.Certificate.SharedKeys.v24863,
       maskMove1044)]⟩,
     ⟨(blockIndex 64), (blockIndex 142), mark64, mark142, template395, [
       (EN.Certificate.SharedKeys.v24472, maskMove413), (EN.Certificate.SharedKeys.v24866,
       maskMove1043)]⟩,
     ⟨(blockIndex 64), (blockIndex 143), mark64, mark143, template395, [
       (EN.Certificate.SharedKeys.v24478, maskMove413), (EN.Certificate.SharedKeys.v24868,
       maskMove1043)]⟩,
     ⟨(blockIndex 64), (blockIndex 144), mark64, mark144, template395, [
       (EN.Certificate.SharedKeys.v24475, maskMove413), (EN.Certificate.SharedKeys.v24862,
       maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 145), mark64, mark145, template395, [
       (EN.Certificate.SharedKeys.v24478, maskMove412), (EN.Certificate.SharedKeys.v24866,
       maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 146), mark64, mark146, template396, [
       (EN.Certificate.SharedKeys.v24500, maskMove418), (EN.Certificate.SharedKeys.v24879,
       maskMove1048)]⟩,
     ⟨(blockIndex 64), (blockIndex 147), mark64, mark147, template396, [
       (EN.Certificate.SharedKeys.v24494, maskMove418), (EN.Certificate.SharedKeys.v24880,
       maskMove1049)]⟩,
     ⟨(blockIndex 64), (blockIndex 148), mark64, mark148, template396, [
       (EN.Certificate.SharedKeys.v24505, maskMove418), (EN.Certificate.SharedKeys.v24883,
       maskMove1048)]⟩,
     ⟨(blockIndex 64), (blockIndex 149), mark64, mark149, template396, [
       (EN.Certificate.SharedKeys.v24487, maskMove418), (EN.Certificate.SharedKeys.v24872,
       maskMove1048)]⟩,
     ⟨(blockIndex 64), (blockIndex 150), mark64, mark150, template396, [
       (EN.Certificate.SharedKeys.v24514, maskMove418), (EN.Certificate.SharedKeys.v24885,
       maskMove1048)]⟩,
     ⟨(blockIndex 64), (blockIndex 151), mark64, mark151, template396, [
       (EN.Certificate.SharedKeys.v24509, maskMove418), (EN.Certificate.SharedKeys.v24879,
       maskMove1051)]⟩,
     ⟨(blockIndex 64), (blockIndex 152), mark64, mark152, template396, [
       (EN.Certificate.SharedKeys.v24512, maskMove418), (EN.Certificate.SharedKeys.v24883,
       maskMove1051)]⟩,
     ⟨(blockIndex 64), (blockIndex 153), mark64, mark153, template397, [
       (EN.Certificate.SharedKeys.v24703, maskMove426), (EN.Certificate.SharedKeys.v24920,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 154), mark64, mark154, template397, [
       (EN.Certificate.SharedKeys.v24699, maskMove426), (EN.Certificate.SharedKeys.v24924,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 155), mark64, mark155, template397, [
       (EN.Certificate.SharedKeys.v24706, maskMove426), (EN.Certificate.SharedKeys.v24927,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 156), mark64, mark156, template397, [
       (EN.Certificate.SharedKeys.v24709, maskMove426), (EN.Certificate.SharedKeys.v24929,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 157), mark64, mark157, template397, [
       (EN.Certificate.SharedKeys.v24681, maskMove426), (EN.Certificate.SharedKeys.v24894,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 158), mark64, mark158, template397, [
       (EN.Certificate.SharedKeys.v24688, maskMove426), (EN.Certificate.SharedKeys.v24909,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 159), mark64, mark159, template397, [
       (EN.Certificate.SharedKeys.v24694, maskMove426), (EN.Certificate.SharedKeys.v24915,
       maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 160), mark64, mark160, template398, [
       (EN.Certificate.SharedKeys.v24748, maskMove429), (EN.Certificate.SharedKeys.v24975,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 161), mark64, mark161, template398, [
       (EN.Certificate.SharedKeys.v24744, maskMove429), (EN.Certificate.SharedKeys.v24979,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 162), mark64, mark162, template398, [
       (EN.Certificate.SharedKeys.v24751, maskMove429), (EN.Certificate.SharedKeys.v24982,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 163), mark64, mark163, template398, [
       (EN.Certificate.SharedKeys.v24718, maskMove429), (EN.Certificate.SharedKeys.v24940,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 164), mark64, mark164, template398, [
       (EN.Certificate.SharedKeys.v24754, maskMove429), (EN.Certificate.SharedKeys.v24984,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 165), mark64, mark165, template398, [
       (EN.Certificate.SharedKeys.v24726, maskMove429), (EN.Certificate.SharedKeys.v24949,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 166), mark64, mark166, template398, [
       (EN.Certificate.SharedKeys.v24733, maskMove429), (EN.Certificate.SharedKeys.v24964,
       maskMove1062)]⟩] (by checked_rfl)

end Representatives7776

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7808


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 167), mark64, mark167, template398, [
      (EN.Certificate.SharedKeys.v24739, maskMove429), (EN.Certificate.SharedKeys.v24970,
      maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 168), mark64, mark168, template399, [
       (EN.Certificate.SharedKeys.v18069, maskMove553), (EN.Certificate.SharedKeys.v24700,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 169), mark64, mark169, template399, [
       (EN.Certificate.SharedKeys.v18057, maskMove553), (EN.Certificate.SharedKeys.v24704,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 170), mark64, mark170, template399, [
       (EN.Certificate.SharedKeys.v18071, maskMove553), (EN.Certificate.SharedKeys.v24707,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 171), mark64, mark171, template399, [
       (EN.Certificate.SharedKeys.v18070, maskMove553), (EN.Certificate.SharedKeys.v24709,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 172), mark64, mark172, template399, [
       (EN.Certificate.SharedKeys.v18063, maskMove553), (EN.Certificate.SharedKeys.v24682,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 173), mark64, mark173, template399, [
       (EN.Certificate.SharedKeys.v18072, maskMove553), (EN.Certificate.SharedKeys.v24695,
       maskMove1237)]⟩,
     ⟨(blockIndex 64), (blockIndex 174), mark64, mark174, template400, [
       (EN.Certificate.SharedKeys.v21838, maskMove555), (EN.Certificate.SharedKeys.v24745,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 175), mark64, mark175, template400, [
       (EN.Certificate.SharedKeys.v21824, maskMove555), (EN.Certificate.SharedKeys.v24749,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 176), mark64, mark176, template400, [
       (EN.Certificate.SharedKeys.v21841, maskMove555), (EN.Certificate.SharedKeys.v24752,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 177), mark64, mark177, template400, [
       (EN.Certificate.SharedKeys.v21840, maskMove555), (EN.Certificate.SharedKeys.v24719,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 178), mark64, mark178, template400, [
       (EN.Certificate.SharedKeys.v21839, maskMove555), (EN.Certificate.SharedKeys.v24754,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 179), mark64, mark179, template400, [
       (EN.Certificate.SharedKeys.v21831, maskMove555), (EN.Certificate.SharedKeys.v24727,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 180), mark64, mark180, template400, [
       (EN.Certificate.SharedKeys.v21842, maskMove555), (EN.Certificate.SharedKeys.v24740,
       maskMove1240)]⟩,
     ⟨(blockIndex 64), (blockIndex 181), mark64, mark181, template401, [
       (EN.Certificate.SharedKeys.v18834, maskMove562), (EN.Certificate.SharedKeys.v24790,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 182), mark64, mark182, template401, [
       (EN.Certificate.SharedKeys.v18831, maskMove563), (EN.Certificate.SharedKeys.v24794,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 183), mark64, mark183, template401, [
       (EN.Certificate.SharedKeys.v18839, maskMove563), (EN.Certificate.SharedKeys.v24797,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 184), mark64, mark184, template401, [
       (EN.Certificate.SharedKeys.v18838, maskMove562), (EN.Certificate.SharedKeys.v24799,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 185), mark64, mark185, template401, [
       (EN.Certificate.SharedKeys.v18834, maskMove564), (EN.Certificate.SharedKeys.v24764,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 186), mark64, mark186, template401, [
       (EN.Certificate.SharedKeys.v18831, maskMove565), (EN.Certificate.SharedKeys.v24772,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 187), mark64, mark187, template401, [
       (EN.Certificate.SharedKeys.v18839, maskMove565), (EN.Certificate.SharedKeys.v24785,
       maskMove1247)]⟩,
     ⟨(blockIndex 64), (blockIndex 188), mark64, mark188, template402, [
       (EN.Certificate.SharedKeys.v22488, maskMove567), (EN.Certificate.SharedKeys.v24845,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 189), mark64, mark189, template402, [
       (EN.Certificate.SharedKeys.v22485, maskMove568), (EN.Certificate.SharedKeys.v24849,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 190), mark64, mark190, template402, [
       (EN.Certificate.SharedKeys.v22495, maskMove568), (EN.Certificate.SharedKeys.v24852,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 191), mark64, mark191, template402, [
       (EN.Certificate.SharedKeys.v22494, maskMove568), (EN.Certificate.SharedKeys.v24810,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 192), mark64, mark192, template402, [
       (EN.Certificate.SharedKeys.v22493, maskMove567), (EN.Certificate.SharedKeys.v24854,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 193), mark64, mark193, template402, [
       (EN.Certificate.SharedKeys.v22488, maskMove569), (EN.Certificate.SharedKeys.v24819,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 194), mark64, mark194, template402, [
       (EN.Certificate.SharedKeys.v22485, maskMove570), (EN.Certificate.SharedKeys.v24827,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 195), mark64, mark195, template402, [
       (EN.Certificate.SharedKeys.v22495, maskMove570), (EN.Certificate.SharedKeys.v24840,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 196), mark64, mark196, template403, [
       (EN.Certificate.SharedKeys.v24639, maskMove605), (EN.Certificate.SharedKeys.v24923,
       maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 197), mark64, mark197, template403, [
       (EN.Certificate.SharedKeys.v24633, maskMove605), (EN.Certificate.SharedKeys.v24919,
       maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 198), mark64, mark198, template403, [
       (EN.Certificate.SharedKeys.v24643, maskMove605), (EN.Certificate.SharedKeys.v24926,
       maskMove1283)]⟩] (by checked_rfl)

end Representatives7808

namespace Representatives7840


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 199), mark64, mark199, template403, [
      (EN.Certificate.SharedKeys.v24646, maskMove605), (EN.Certificate.SharedKeys.v24929,
      maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 200), mark64, mark200, template403, [
       (EN.Certificate.SharedKeys.v24639, maskMove606), (EN.Certificate.SharedKeys.v24901,
       maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 201), mark64, mark201, template403, [
       (EN.Certificate.SharedKeys.v24633, maskMove606), (EN.Certificate.SharedKeys.v24893,
       maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 202), mark64, mark202, template403, [
       (EN.Certificate.SharedKeys.v24643, maskMove606), (EN.Certificate.SharedKeys.v24914,
       maskMove1283)]⟩,
     ⟨(blockIndex 64), (blockIndex 203), mark64, mark203, template404, [
       (EN.Certificate.SharedKeys.v24666, maskMove608), (EN.Certificate.SharedKeys.v24978,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), mark64, mark204, template404, [
       (EN.Certificate.SharedKeys.v24660, maskMove608), (EN.Certificate.SharedKeys.v24974,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 205), mark64, mark205, template404, [
       (EN.Certificate.SharedKeys.v24670, maskMove608), (EN.Certificate.SharedKeys.v24981,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), mark64, mark206, template404, [
       (EN.Certificate.SharedKeys.v24652, maskMove608), (EN.Certificate.SharedKeys.v24939,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 207), mark64, mark207, template404, [
       (EN.Certificate.SharedKeys.v24673, maskMove608), (EN.Certificate.SharedKeys.v24984,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), mark64, mark208, template404, [
       (EN.Certificate.SharedKeys.v24666, maskMove609), (EN.Certificate.SharedKeys.v24956,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 209), mark64, mark209, template404, [
       (EN.Certificate.SharedKeys.v24660, maskMove609), (EN.Certificate.SharedKeys.v24948,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), mark64, mark210, template404, [
       (EN.Certificate.SharedKeys.v24670, maskMove609), (EN.Certificate.SharedKeys.v24969,
       maskMove1287)]⟩,
     ⟨(blockIndex 64), (blockIndex 211), mark64, mark211, template405, [
       (EN.Certificate.SharedKeys.v24793, maskMove616), (EN.Certificate.SharedKeys.v25012,
       maskMove1296)]⟩,
     ⟨(blockIndex 64), (blockIndex 212), mark64, mark212, template405, [
       (EN.Certificate.SharedKeys.v24789, maskMove616), (EN.Certificate.SharedKeys.v25011,
       maskMove1297)]⟩,
     ⟨(blockIndex 64), (blockIndex 213), mark64, mark213, template405, [
       (EN.Certificate.SharedKeys.v24796, maskMove616), (EN.Certificate.SharedKeys.v25014,
       maskMove1297)]⟩,
     ⟨(blockIndex 64), (blockIndex 214), mark64, mark214, template405, [
       (EN.Certificate.SharedKeys.v24799, maskMove616), (EN.Certificate.SharedKeys.v25016,
       maskMove1296)]⟩,
     ⟨(blockIndex 64), (blockIndex 215), mark64, mark215, template405, [
       (EN.Certificate.SharedKeys.v24771, maskMove616), (EN.Certificate.SharedKeys.v24995,
       maskMove1296)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), mark64, mark216, template405, [
       (EN.Certificate.SharedKeys.v24778, maskMove616), (EN.Certificate.SharedKeys.v25002,
       maskMove1297)]⟩,
     ⟨(blockIndex 64), (blockIndex 217), mark64, mark217, template405, [
       (EN.Certificate.SharedKeys.v24763, maskMove616), (EN.Certificate.SharedKeys.v24994,
       maskMove1297)]⟩,
     ⟨(blockIndex 64), (blockIndex 218), mark64, mark218, template405, [
       (EN.Certificate.SharedKeys.v24784, maskMove616), (EN.Certificate.SharedKeys.v25007,
       maskMove1297)]⟩,
     ⟨(blockIndex 64), (blockIndex 219), mark64, mark219, template406, [
       (EN.Certificate.SharedKeys.v24848, maskMove619), (EN.Certificate.SharedKeys.v25050,
       maskMove1300)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), mark64, mark220, template406, [
       (EN.Certificate.SharedKeys.v24844, maskMove619), (EN.Certificate.SharedKeys.v25049,
       maskMove1301)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), mark64, mark221, template406, [
       (EN.Certificate.SharedKeys.v24851, maskMove619), (EN.Certificate.SharedKeys.v25052,
       maskMove1301)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), mark64, mark222, template406, [
       (EN.Certificate.SharedKeys.v24809, maskMove619), (EN.Certificate.SharedKeys.v25023,
       maskMove1301)]⟩,
     ⟨(blockIndex 64), (blockIndex 223), mark64, mark223, template406, [
       (EN.Certificate.SharedKeys.v24854, maskMove619), (EN.Certificate.SharedKeys.v25054,
       maskMove1300)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), mark64, mark224, template406, [
       (EN.Certificate.SharedKeys.v24826, maskMove619), (EN.Certificate.SharedKeys.v25033,
       maskMove1300)]⟩,
     ⟨(blockIndex 64), (blockIndex 225), mark64, mark225, template406, [
       (EN.Certificate.SharedKeys.v24833, maskMove619), (EN.Certificate.SharedKeys.v25040,
       maskMove1301)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), mark64, mark226, template406, [
       (EN.Certificate.SharedKeys.v24818, maskMove619), (EN.Certificate.SharedKeys.v25032,
       maskMove1301)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), mark64, mark227, template406, [
       (EN.Certificate.SharedKeys.v24839, maskMove619), (EN.Certificate.SharedKeys.v25045,
       maskMove1301)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), mark65, mark65, template407, [
       (EN.Certificate.SharedKeys.v16797, maskMove261), (EN.Certificate.SharedKeys.v21667,
       maskMove910)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), mark65, mark66, template407, [
       (EN.Certificate.SharedKeys.v16792, maskMove261), (EN.Certificate.SharedKeys.v21668,
       maskMove910)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), mark65, mark67, template407, [
       (EN.Certificate.SharedKeys.v16799, maskMove261), (EN.Certificate.SharedKeys.v21669,
       maskMove910)]⟩] (by checked_rfl)

end Representatives7840

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7872


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 68), mark65, mark68, template407, [
      (EN.Certificate.SharedKeys.v16798, maskMove262), (EN.Certificate.SharedKeys.v21668,
      maskMove913)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), mark65, mark69, template407, [
       (EN.Certificate.SharedKeys.v16801, maskMove261), (EN.Certificate.SharedKeys.v21670,
       maskMove910)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), mark65, mark70, template407, [
       (EN.Certificate.SharedKeys.v16800, maskMove262), (EN.Certificate.SharedKeys.v21671,
       maskMove911)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), mark65, mark71, template408, [
       (EN.Certificate.SharedKeys.v18019, maskMove265), (EN.Certificate.SharedKeys.v21927,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), mark65, mark72, template408, [
       (EN.Certificate.SharedKeys.v18020, maskMove265), (EN.Certificate.SharedKeys.v21928,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), mark65, mark73, template408, [
       (EN.Certificate.SharedKeys.v18022, maskMove265), (EN.Certificate.SharedKeys.v21929,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), mark65, mark74, template408, [
       (EN.Certificate.SharedKeys.v18024, maskMove265), (EN.Certificate.SharedKeys.v21931,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), mark65, mark75, template408, [
       (EN.Certificate.SharedKeys.v18023, maskMove265), (EN.Certificate.SharedKeys.v21930,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), mark65, mark76, template408, [
       (EN.Certificate.SharedKeys.v18025, maskMove265), (EN.Certificate.SharedKeys.v21932,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), mark65, mark77, template409, [
       (EN.Certificate.SharedKeys.v18155, maskMove268), (EN.Certificate.SharedKeys.v21989,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 78), mark65, mark78, template409, [
       (EN.Certificate.SharedKeys.v18156, maskMove268), (EN.Certificate.SharedKeys.v21991,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 79), mark65, mark79, template409, [
       (EN.Certificate.SharedKeys.v18159, maskMove268), (EN.Certificate.SharedKeys.v21992,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 80), mark65, mark80, template409, [
       (EN.Certificate.SharedKeys.v18157, maskMove268), (EN.Certificate.SharedKeys.v21990,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 81), mark65, mark81, template409, [
       (EN.Certificate.SharedKeys.v18161, maskMove268), (EN.Certificate.SharedKeys.v21994,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 82), mark65, mark82, template409, [
       (EN.Certificate.SharedKeys.v18160, maskMove268), (EN.Certificate.SharedKeys.v21993,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 83), mark65, mark83, template409, [
       (EN.Certificate.SharedKeys.v18162, maskMove268), (EN.Certificate.SharedKeys.v21995,
       maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 84), mark65, mark84, template410, [
       (EN.Certificate.SharedKeys.v18224, maskMove276), (EN.Certificate.SharedKeys.v22335,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 85), mark65, mark85, template410, [
       (EN.Certificate.SharedKeys.v18217, maskMove276), (EN.Certificate.SharedKeys.v22328,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 86), mark65, mark86, template410, [
       (EN.Certificate.SharedKeys.v18226, maskMove276), (EN.Certificate.SharedKeys.v22336,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 87), mark65, mark87, template410, [
       (EN.Certificate.SharedKeys.v18230, maskMove276), (EN.Certificate.SharedKeys.v22338,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 88), mark65, mark88, template410, [
       (EN.Certificate.SharedKeys.v18229, maskMove276), (EN.Certificate.SharedKeys.v22337,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 89), mark65, mark89, template410, [
       (EN.Certificate.SharedKeys.v18227, maskMove276), (EN.Certificate.SharedKeys.v22339,
       maskMove929)]⟩,
     ⟨(blockIndex 65), (blockIndex 90), mark65, mark90, template411, [
       (EN.Certificate.SharedKeys.v18315, maskMove278), (EN.Certificate.SharedKeys.v22413,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 91), mark65, mark91, template411, [
       (EN.Certificate.SharedKeys.v18300, maskMove278), (EN.Certificate.SharedKeys.v22406,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 92), mark65, mark92, template411, [
       (EN.Certificate.SharedKeys.v18317, maskMove278), (EN.Certificate.SharedKeys.v22414,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 93), mark65, mark93, template411, [
       (EN.Certificate.SharedKeys.v18308, maskMove278), (EN.Certificate.SharedKeys.v22398,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 94), mark65, mark94, template411, [
       (EN.Certificate.SharedKeys.v18321, maskMove278), (EN.Certificate.SharedKeys.v22416,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 95), mark65, mark95, template411, [
       (EN.Certificate.SharedKeys.v18320, maskMove278), (EN.Certificate.SharedKeys.v22415,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 96), mark65, mark96, template411, [
       (EN.Certificate.SharedKeys.v18318, maskMove278), (EN.Certificate.SharedKeys.v22417,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 97), mark65, mark97, template412, [
       (EN.Certificate.SharedKeys.v22190, maskMove289), (EN.Certificate.SharedKeys.v24325,
       maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 98), mark65, mark98, template412, [
       (EN.Certificate.SharedKeys.v22182, maskMove289), (EN.Certificate.SharedKeys.v24326,
       maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 99), mark65, mark99, template412, [
       (EN.Certificate.SharedKeys.v22192, maskMove289), (EN.Certificate.SharedKeys.v24327,
       maskMove940)]⟩] (by checked_rfl)

end Representatives7872

namespace Representatives7904


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 100), mark65, mark100, template412, [
      (EN.Certificate.SharedKeys.v22197, maskMove289), (EN.Certificate.SharedKeys.v24331,
      maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 101), mark65, mark101, template412, [
       (EN.Certificate.SharedKeys.v22195, maskMove289), (EN.Certificate.SharedKeys.v24328,
       maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 102), mark65, mark102, template412, [
       (EN.Certificate.SharedKeys.v22196, maskMove289), (EN.Certificate.SharedKeys.v24330,
       maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), mark65, mark103, template412, [
       (EN.Certificate.SharedKeys.v22193, maskMove289), (EN.Certificate.SharedKeys.v24329,
       maskMove940)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), mark65, mark104, template413, [
       (EN.Certificate.SharedKeys.v22290, maskMove291), (EN.Certificate.SharedKeys.v24373,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), mark65, mark105, template413, [
       (EN.Certificate.SharedKeys.v22273, maskMove291), (EN.Certificate.SharedKeys.v24374,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), mark65, mark106, template413, [
       (EN.Certificate.SharedKeys.v22292, maskMove291), (EN.Certificate.SharedKeys.v24375,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), mark65, mark107, template413, [
       (EN.Certificate.SharedKeys.v22282, maskMove291), (EN.Certificate.SharedKeys.v24365,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), mark65, mark108, template413, [
       (EN.Certificate.SharedKeys.v22297, maskMove291), (EN.Certificate.SharedKeys.v24379,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), mark65, mark109, template413, [
       (EN.Certificate.SharedKeys.v22295, maskMove291), (EN.Certificate.SharedKeys.v24376,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), mark65, mark110, template413, [
       (EN.Certificate.SharedKeys.v22296, maskMove291), (EN.Certificate.SharedKeys.v24378,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), mark65, mark111, template413, [
       (EN.Certificate.SharedKeys.v22293, maskMove291), (EN.Certificate.SharedKeys.v24377,
       maskMove944)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), mark65, mark121, template414, [
       (EN.Certificate.SharedKeys.v24132, maskMove397), (EN.Certificate.SharedKeys.v24525,
       maskMove1031)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), mark65, mark122, template414, [
       (EN.Certificate.SharedKeys.v24134, maskMove395), (EN.Certificate.SharedKeys.v24526,
       maskMove1030)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), mark65, mark123, template414, [
       (EN.Certificate.SharedKeys.v24134, maskMove397), (EN.Certificate.SharedKeys.v24526,
       maskMove1031)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), mark65, mark124, template414, [
       (EN.Certificate.SharedKeys.v24134, maskMove398), (EN.Certificate.SharedKeys.v24518,
       maskMove1030)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), mark65, mark125, template414, [
       (EN.Certificate.SharedKeys.v24133, maskMove397), (EN.Certificate.SharedKeys.v24529,
       maskMove1031)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), mark65, mark126, template414, [
       (EN.Certificate.SharedKeys.v24135, maskMove397), (EN.Certificate.SharedKeys.v24528,
       maskMove1030)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), mark65, mark127, template415, [
       (EN.Certificate.SharedKeys.v22079, maskMove402), (EN.Certificate.SharedKeys.v24756,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), mark65, mark128, template415, [
       (EN.Certificate.SharedKeys.v22084, maskMove402), (EN.Certificate.SharedKeys.v24758,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), mark65, mark129, template415, [
       (EN.Certificate.SharedKeys.v22082, maskMove402), (EN.Certificate.SharedKeys.v24759,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), mark65, mark130, template415, [
       (EN.Certificate.SharedKeys.v22081, maskMove402), (EN.Certificate.SharedKeys.v24763,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), mark65, mark131, template415, [
       (EN.Certificate.SharedKeys.v22080, maskMove402), (EN.Certificate.SharedKeys.v24760,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), mark65, mark132, template415, [
       (EN.Certificate.SharedKeys.v22083, maskMove402), (EN.Certificate.SharedKeys.v24762,
       maskMove1034)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), mark65, mark133, template416, [
       (EN.Certificate.SharedKeys.v24175, maskMove405), (EN.Certificate.SharedKeys.v24811,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), mark65, mark134, template416, [
       (EN.Certificate.SharedKeys.v24179, maskMove405), (EN.Certificate.SharedKeys.v24813,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), mark65, mark135, template416, [
       (EN.Certificate.SharedKeys.v24180, maskMove405), (EN.Certificate.SharedKeys.v24814,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), mark65, mark136, template416, [
       (EN.Certificate.SharedKeys.v24178, maskMove405), (EN.Certificate.SharedKeys.v24802,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), mark65, mark137, template416, [
       (EN.Certificate.SharedKeys.v24177, maskMove405), (EN.Certificate.SharedKeys.v24818,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), mark65, mark138, template416, [
       (EN.Certificate.SharedKeys.v24176, maskMove405), (EN.Certificate.SharedKeys.v24815,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), mark65, mark139, template416, [
       (EN.Certificate.SharedKeys.v24181, maskMove405), (EN.Certificate.SharedKeys.v24817,
       maskMove1037)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), mark65, mark140, template417, [
       (EN.Certificate.SharedKeys.v24549, maskMove414), (EN.Certificate.SharedKeys.v24895,
       maskMove1047)]⟩] (by checked_rfl)

end Representatives7904

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives7936


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 141), mark65, mark141, template417, [
      (EN.Certificate.SharedKeys.v24545, maskMove414), (EN.Certificate.SharedKeys.v24896,
      maskMove1047)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), mark65, mark142, template417, [
       (EN.Certificate.SharedKeys.v24550, maskMove416), (EN.Certificate.SharedKeys.v24897,
       maskMove1047)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), mark65, mark143, template417, [
       (EN.Certificate.SharedKeys.v24553, maskMove414), (EN.Certificate.SharedKeys.v24902,
       maskMove1047)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), mark65, mark144, template417, [
       (EN.Certificate.SharedKeys.v24551, maskMove414), (EN.Certificate.SharedKeys.v24899,
       maskMove1047)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), mark65, mark145, template417, [
       (EN.Certificate.SharedKeys.v24552, maskMove414), (EN.Certificate.SharedKeys.v24900,
       maskMove1047)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), mark65, mark146, template418, [
       (EN.Certificate.SharedKeys.v24578, maskMove419), (EN.Certificate.SharedKeys.v24950,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), mark65, mark147, template418, [
       (EN.Certificate.SharedKeys.v24572, maskMove419), (EN.Certificate.SharedKeys.v24951,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), mark65, mark148, template418, [
       (EN.Certificate.SharedKeys.v24579, maskMove419), (EN.Certificate.SharedKeys.v24952,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), mark65, mark149, template418, [
       (EN.Certificate.SharedKeys.v24564, maskMove419), (EN.Certificate.SharedKeys.v24933,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), mark65, mark150, template418, [
       (EN.Certificate.SharedKeys.v24582, maskMove419), (EN.Certificate.SharedKeys.v24957,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), mark65, mark151, template418, [
       (EN.Certificate.SharedKeys.v24580, maskMove419), (EN.Certificate.SharedKeys.v24954,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), mark65, mark152, template418, [
       (EN.Certificate.SharedKeys.v24581, maskMove419), (EN.Certificate.SharedKeys.v24955,
       maskMove1052)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), mark65, mark153, template419, [
       (EN.Certificate.SharedKeys.v25164, maskMove427), (EN.Certificate.SharedKeys.v25372,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), mark65, mark154, template419, [
       (EN.Certificate.SharedKeys.v25156, maskMove427), (EN.Certificate.SharedKeys.v25373,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), mark65, mark155, template419, [
       (EN.Certificate.SharedKeys.v25165, maskMove427), (EN.Certificate.SharedKeys.v25374,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), mark65, mark156, template419, [
       (EN.Certificate.SharedKeys.v25170, maskMove427), (EN.Certificate.SharedKeys.v25379,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), mark65, mark157, template419, [
       (EN.Certificate.SharedKeys.v25166, maskMove427), (EN.Certificate.SharedKeys.v25366,
       maskMove1061)]⟩,
     ⟨(blockIndex 65), (blockIndex 158), mark65, mark158, template419, [
       (EN.Certificate.SharedKeys.v25167, maskMove427), (EN.Certificate.SharedKeys.v25376,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 159), mark65, mark159, template419, [
       (EN.Certificate.SharedKeys.v25168, maskMove427), (EN.Certificate.SharedKeys.v25377,
       maskMove1060)]⟩,
     ⟨(blockIndex 65), (blockIndex 160), mark65, mark160, template420, [
       (EN.Certificate.SharedKeys.v25210, maskMove430), (EN.Certificate.SharedKeys.v25408,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 161), mark65, mark161, template420, [
       (EN.Certificate.SharedKeys.v25202, maskMove430), (EN.Certificate.SharedKeys.v25409,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 162), mark65, mark162, template420, [
       (EN.Certificate.SharedKeys.v25211, maskMove430), (EN.Certificate.SharedKeys.v25410,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 163), mark65, mark163, template420, [
       (EN.Certificate.SharedKeys.v25194, maskMove430), (EN.Certificate.SharedKeys.v25394,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 164), mark65, mark164, template420, [
       (EN.Certificate.SharedKeys.v25216, maskMove430), (EN.Certificate.SharedKeys.v25415,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 165), mark65, mark165, template420, [
       (EN.Certificate.SharedKeys.v25212, maskMove430), (EN.Certificate.SharedKeys.v25402,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 166), mark65, mark166, template420, [
       (EN.Certificate.SharedKeys.v25213, maskMove430), (EN.Certificate.SharedKeys.v25412,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 167), mark65, mark167, template420, [
       (EN.Certificate.SharedKeys.v25214, maskMove430), (EN.Certificate.SharedKeys.v25413,
       maskMove1063)]⟩,
     ⟨(blockIndex 65), (blockIndex 168), mark65, mark168, template421, [
       (EN.Certificate.SharedKeys.v24488, maskMove554), (EN.Certificate.SharedKeys.v25055,
       maskMove1238)]⟩,
     ⟨(blockIndex 65), (blockIndex 169), mark65, mark169, template421, [
       (EN.Certificate.SharedKeys.v24481, maskMove554), (EN.Certificate.SharedKeys.v25056,
       maskMove1238)]⟩,
     ⟨(blockIndex 65), (blockIndex 170), mark65, mark170, template421, [
       (EN.Certificate.SharedKeys.v24489, maskMove554), (EN.Certificate.SharedKeys.v25057,
       maskMove1238)]⟩,
     ⟨(blockIndex 65), (blockIndex 171), mark65, mark171, template421, [
       (EN.Certificate.SharedKeys.v24494, maskMove554), (EN.Certificate.SharedKeys.v25060,
       maskMove1238)]⟩,
     ⟨(blockIndex 65), (blockIndex 172), mark65, mark172, template421, [
       (EN.Certificate.SharedKeys.v24491, maskMove554), (EN.Certificate.SharedKeys.v25058,
       maskMove1238)]⟩] (by checked_rfl)

end Representatives7936

namespace Representatives7968


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 173), mark65, mark173, template421, [
      (EN.Certificate.SharedKeys.v24493, maskMove554), (EN.Certificate.SharedKeys.v25059,
      maskMove1238)]⟩,
     ⟨(blockIndex 65), (blockIndex 174), mark65, mark174, template422, [
       (EN.Certificate.SharedKeys.v24525, maskMove556), (EN.Certificate.SharedKeys.v25094,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 175), mark65, mark175, template422, [
       (EN.Certificate.SharedKeys.v24518, maskMove556), (EN.Certificate.SharedKeys.v25095,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 176), mark65, mark176, template422, [
       (EN.Certificate.SharedKeys.v24526, maskMove556), (EN.Certificate.SharedKeys.v25096,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 177), mark65, mark177, template422, [
       (EN.Certificate.SharedKeys.v24518, maskMove557), (EN.Certificate.SharedKeys.v25087,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 178), mark65, mark178, template422, [
       (EN.Certificate.SharedKeys.v24529, maskMove556), (EN.Certificate.SharedKeys.v25099,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 179), mark65, mark179, template422, [
       (EN.Certificate.SharedKeys.v24527, maskMove556), (EN.Certificate.SharedKeys.v25097,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 180), mark65, mark180, template422, [
       (EN.Certificate.SharedKeys.v24528, maskMove557), (EN.Certificate.SharedKeys.v25098,
       maskMove1241)]⟩,
     ⟨(blockIndex 65), (blockIndex 181), mark65, mark181, template423, [
       (EN.Certificate.SharedKeys.v24756, maskMove566), (EN.Certificate.SharedKeys.v25310,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 182), mark65, mark182, template423, [
       (EN.Certificate.SharedKeys.v24757, maskMove566), (EN.Certificate.SharedKeys.v25311,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 183), mark65, mark183, template423, [
       (EN.Certificate.SharedKeys.v24759, maskMove566), (EN.Certificate.SharedKeys.v25312,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 184), mark65, mark184, template423, [
       (EN.Certificate.SharedKeys.v24763, maskMove566), (EN.Certificate.SharedKeys.v25316,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 185), mark65, mark185, template423, [
       (EN.Certificate.SharedKeys.v24760, maskMove566), (EN.Certificate.SharedKeys.v25313,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 186), mark65, mark186, template423, [
       (EN.Certificate.SharedKeys.v24761, maskMove566), (EN.Certificate.SharedKeys.v25314,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 187), mark65, mark187, template423, [
       (EN.Certificate.SharedKeys.v24762, maskMove566), (EN.Certificate.SharedKeys.v25315,
       maskMove1248)]⟩,
     ⟨(blockIndex 65), (blockIndex 188), mark65, mark188, template424, [
       (EN.Certificate.SharedKeys.v24811, maskMove571), (EN.Certificate.SharedKeys.v25339,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 189), mark65, mark189, template424, [
       (EN.Certificate.SharedKeys.v24812, maskMove571), (EN.Certificate.SharedKeys.v25340,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 190), mark65, mark190, template424, [
       (EN.Certificate.SharedKeys.v24814, maskMove571), (EN.Certificate.SharedKeys.v25341,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 191), mark65, mark191, template424, [
       (EN.Certificate.SharedKeys.v24802, maskMove571), (EN.Certificate.SharedKeys.v25334,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 192), mark65, mark192, template424, [
       (EN.Certificate.SharedKeys.v24818, maskMove571), (EN.Certificate.SharedKeys.v25345,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 193), mark65, mark193, template424, [
       (EN.Certificate.SharedKeys.v24815, maskMove571), (EN.Certificate.SharedKeys.v25342,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 194), mark65, mark194, template424, [
       (EN.Certificate.SharedKeys.v24816, maskMove571), (EN.Certificate.SharedKeys.v25343,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 195), mark65, mark195, template424, [
       (EN.Certificate.SharedKeys.v24817, maskMove571), (EN.Certificate.SharedKeys.v25344,
       maskMove1253)]⟩,
     ⟨(blockIndex 65), (blockIndex 196), mark65, mark196, template425, [
       (EN.Certificate.SharedKeys.v24895, maskMove607), (EN.Certificate.SharedKeys.v25438,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), mark65, mark197, template425, [
       (EN.Certificate.SharedKeys.v24887, maskMove607), (EN.Certificate.SharedKeys.v25430,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), mark65, mark198, template425, [
       (EN.Certificate.SharedKeys.v24897, maskMove607), (EN.Certificate.SharedKeys.v25439,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 199), mark65, mark199, template425, [
       (EN.Certificate.SharedKeys.v24902, maskMove607), (EN.Certificate.SharedKeys.v25442,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 200), mark65, mark200, template425, [
       (EN.Certificate.SharedKeys.v24899, maskMove607), (EN.Certificate.SharedKeys.v25440,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), mark65, mark201, template425, [
       (EN.Certificate.SharedKeys.v24898, maskMove607), (EN.Certificate.SharedKeys.v25432,
       maskMove1286)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), mark65, mark202, template425, [
       (EN.Certificate.SharedKeys.v24900, maskMove607), (EN.Certificate.SharedKeys.v25441,
       maskMove1284)]⟩,
     ⟨(blockIndex 65), (blockIndex 203), mark65, mark203, template426, [
       (EN.Certificate.SharedKeys.v24950, maskMove610), (EN.Certificate.SharedKeys.v25467,
       maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), mark65, mark204, template426, [
       (EN.Certificate.SharedKeys.v24942, maskMove610), (EN.Certificate.SharedKeys.v25459,
       maskMove1288)]⟩] (by checked_rfl)

end Representatives7968

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8000


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 205), mark65, mark205, template426, [
      (EN.Certificate.SharedKeys.v24952, maskMove610), (EN.Certificate.SharedKeys.v25468,
      maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), mark65, mark206, template426, [
       (EN.Certificate.SharedKeys.v24933, maskMove610), (EN.Certificate.SharedKeys.v25453,
       maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 207), mark65, mark207, template426, [
       (EN.Certificate.SharedKeys.v24957, maskMove610), (EN.Certificate.SharedKeys.v25471,
       maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 208), mark65, mark208, template426, [
       (EN.Certificate.SharedKeys.v24954, maskMove610), (EN.Certificate.SharedKeys.v25469,
       maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), mark65, mark209, template426, [
       (EN.Certificate.SharedKeys.v24953, maskMove610), (EN.Certificate.SharedKeys.v25461,
       maskMove1290)]⟩,
     ⟨(blockIndex 65), (blockIndex 210), mark65, mark210, template426, [
       (EN.Certificate.SharedKeys.v24955, maskMove610), (EN.Certificate.SharedKeys.v25470,
       maskMove1288)]⟩,
     ⟨(blockIndex 65), (blockIndex 211), mark65, mark211, template427, [
       (EN.Certificate.SharedKeys.v25372, maskMove617), (EN.Certificate.SharedKeys.v25512,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), mark65, mark212, template427, [
       (EN.Certificate.SharedKeys.v25363, maskMove617), (EN.Certificate.SharedKeys.v25513,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), mark65, mark213, template427, [
       (EN.Certificate.SharedKeys.v25374, maskMove617), (EN.Certificate.SharedKeys.v25514,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), mark65, mark214, template427, [
       (EN.Certificate.SharedKeys.v25379, maskMove617), (EN.Certificate.SharedKeys.v25515,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 215), mark65, mark215, template427, [
       (EN.Certificate.SharedKeys.v25366, maskMove618), (EN.Certificate.SharedKeys.v25484,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), mark65, mark216, template427, [
       (EN.Certificate.SharedKeys.v25376, maskMove617), (EN.Certificate.SharedKeys.v25501,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), mark65, mark217, template427, [
       (EN.Certificate.SharedKeys.v25375, maskMove617), (EN.Certificate.SharedKeys.v25493,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), mark65, mark218, template427, [
       (EN.Certificate.SharedKeys.v25377, maskMove617), (EN.Certificate.SharedKeys.v25507,
       maskMove1298)]⟩,
     ⟨(blockIndex 65), (blockIndex 219), mark65, mark219, template428, [
       (EN.Certificate.SharedKeys.v25408, maskMove620), (EN.Certificate.SharedKeys.v25570,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), mark65, mark220, template428, [
       (EN.Certificate.SharedKeys.v25399, maskMove620), (EN.Certificate.SharedKeys.v25571,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), mark65, mark221, template428, [
       (EN.Certificate.SharedKeys.v25410, maskMove620), (EN.Certificate.SharedKeys.v25572,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), mark65, mark222, template428, [
       (EN.Certificate.SharedKeys.v25394, maskMove620), (EN.Certificate.SharedKeys.v25533,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 223), mark65, mark223, template428, [
       (EN.Certificate.SharedKeys.v25415, maskMove620), (EN.Certificate.SharedKeys.v25573,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), mark65, mark224, template428, [
       (EN.Certificate.SharedKeys.v25402, maskMove621), (EN.Certificate.SharedKeys.v25542,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), mark65, mark225, template428, [
       (EN.Certificate.SharedKeys.v25412, maskMove620), (EN.Certificate.SharedKeys.v25559,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 226), mark65, mark226, template428, [
       (EN.Certificate.SharedKeys.v25411, maskMove620), (EN.Certificate.SharedKeys.v25551,
       maskMove1302)]⟩,
     ⟨(blockIndex 65), (blockIndex 227), mark65, mark227, template428, [
       (EN.Certificate.SharedKeys.v25413, maskMove620), (EN.Certificate.SharedKeys.v25565,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), mark66, mark66, template407, [
       (EN.Certificate.SharedKeys.v16791, maskMove261), (EN.Certificate.SharedKeys.v21672,
       maskMove910)]⟩,
     ⟨(blockIndex 66), (blockIndex 67), mark66, mark67, template407, [
       (EN.Certificate.SharedKeys.v16794, maskMove261), (EN.Certificate.SharedKeys.v21674,
       maskMove910)]⟩,
     ⟨(blockIndex 66), (blockIndex 68), mark66, mark68, template407, [
       (EN.Certificate.SharedKeys.v16793, maskMove262), (EN.Certificate.SharedKeys.v21673,
       maskMove911)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), mark66, mark69, template407, [
       (EN.Certificate.SharedKeys.v16796, maskMove261), (EN.Certificate.SharedKeys.v21675,
       maskMove910)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), mark66, mark70, template407, [
       (EN.Certificate.SharedKeys.v16795, maskMove262), (EN.Certificate.SharedKeys.v21676,
       maskMove911)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), mark66, mark71, template408, [
       (EN.Certificate.SharedKeys.v18020, maskMove265), (EN.Certificate.SharedKeys.v21928,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), mark66, mark72, template408, [
       (EN.Certificate.SharedKeys.v18027, maskMove265), (EN.Certificate.SharedKeys.v21934,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), mark66, mark73, template408, [
       (EN.Certificate.SharedKeys.v18029, maskMove265), (EN.Certificate.SharedKeys.v21936,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), mark66, mark74, template408, [
       (EN.Certificate.SharedKeys.v18031, maskMove265), (EN.Certificate.SharedKeys.v21938,
       maskMove917)]⟩] (by checked_rfl)

end Representatives8000

namespace Representatives8032


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 75), mark66, mark75, template408, [
      (EN.Certificate.SharedKeys.v18030, maskMove265), (EN.Certificate.SharedKeys.v21937,
      maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), mark66, mark76, template408, [
       (EN.Certificate.SharedKeys.v18032, maskMove265), (EN.Certificate.SharedKeys.v21939,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), mark66, mark77, template409, [
       (EN.Certificate.SharedKeys.v18156, maskMove268), (EN.Certificate.SharedKeys.v21991,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 78), mark66, mark78, template409, [
       (EN.Certificate.SharedKeys.v18164, maskMove268), (EN.Certificate.SharedKeys.v22004,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 79), mark66, mark79, template409, [
       (EN.Certificate.SharedKeys.v18167, maskMove268), (EN.Certificate.SharedKeys.v22006,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 80), mark66, mark80, template409, [
       (EN.Certificate.SharedKeys.v18165, maskMove268), (EN.Certificate.SharedKeys.v21998,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 81), mark66, mark81, template409, [
       (EN.Certificate.SharedKeys.v18169, maskMove268), (EN.Certificate.SharedKeys.v22008,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 82), mark66, mark82, template409, [
       (EN.Certificate.SharedKeys.v18168, maskMove268), (EN.Certificate.SharedKeys.v22007,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 83), mark66, mark83, template409, [
       (EN.Certificate.SharedKeys.v18170, maskMove268), (EN.Certificate.SharedKeys.v22009,
       maskMove920)]⟩,
     ⟨(blockIndex 66), (blockIndex 84), mark66, mark84, template410, [
       (EN.Certificate.SharedKeys.v18217, maskMove276), (EN.Certificate.SharedKeys.v22328,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 85), mark66, mark85, template410, [
       (EN.Certificate.SharedKeys.v18216, maskMove276), (EN.Certificate.SharedKeys.v22326,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 86), mark66, mark86, template410, [
       (EN.Certificate.SharedKeys.v18219, maskMove276), (EN.Certificate.SharedKeys.v22329,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 87), mark66, mark87, template410, [
       (EN.Certificate.SharedKeys.v18223, maskMove276), (EN.Certificate.SharedKeys.v22331,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 88), mark66, mark88, template410, [
       (EN.Certificate.SharedKeys.v18222, maskMove276), (EN.Certificate.SharedKeys.v22330,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 89), mark66, mark89, template410, [
       (EN.Certificate.SharedKeys.v18220, maskMove276), (EN.Certificate.SharedKeys.v22332,
       maskMove929)]⟩,
     ⟨(blockIndex 66), (blockIndex 90), mark66, mark90, template411, [
       (EN.Certificate.SharedKeys.v18300, maskMove278), (EN.Certificate.SharedKeys.v22406,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 91), mark66, mark91, template411, [
       (EN.Certificate.SharedKeys.v18298, maskMove278), (EN.Certificate.SharedKeys.v22404,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 92), mark66, mark92, template411, [
       (EN.Certificate.SharedKeys.v18302, maskMove278), (EN.Certificate.SharedKeys.v22407,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 93), mark66, mark93, template411, [
       (EN.Certificate.SharedKeys.v18299, maskMove278), (EN.Certificate.SharedKeys.v22397,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 94), mark66, mark94, template411, [
       (EN.Certificate.SharedKeys.v18306, maskMove278), (EN.Certificate.SharedKeys.v22409,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 95), mark66, mark95, template411, [
       (EN.Certificate.SharedKeys.v18305, maskMove278), (EN.Certificate.SharedKeys.v22408,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 96), mark66, mark96, template411, [
       (EN.Certificate.SharedKeys.v18303, maskMove278), (EN.Certificate.SharedKeys.v22410,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 97), mark66, mark97, template412, [
       (EN.Certificate.SharedKeys.v22182, maskMove289), (EN.Certificate.SharedKeys.v24326,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 98), mark66, mark98, template412, [
       (EN.Certificate.SharedKeys.v22181, maskMove289), (EN.Certificate.SharedKeys.v24333,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 99), mark66, mark99, template412, [
       (EN.Certificate.SharedKeys.v22184, maskMove289), (EN.Certificate.SharedKeys.v24335,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 100), mark66, mark100, template412, [
       (EN.Certificate.SharedKeys.v22189, maskMove289), (EN.Certificate.SharedKeys.v24340,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 101), mark66, mark101, template412, [
       (EN.Certificate.SharedKeys.v22187, maskMove289), (EN.Certificate.SharedKeys.v24336,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 102), mark66, mark102, template412, [
       (EN.Certificate.SharedKeys.v22188, maskMove289), (EN.Certificate.SharedKeys.v24339,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 103), mark66, mark103, template412, [
       (EN.Certificate.SharedKeys.v22185, maskMove289), (EN.Certificate.SharedKeys.v24337,
       maskMove940)]⟩,
     ⟨(blockIndex 66), (blockIndex 104), mark66, mark104, template413, [
       (EN.Certificate.SharedKeys.v22273, maskMove291), (EN.Certificate.SharedKeys.v24374,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 105), mark66, mark105, template413, [
       (EN.Certificate.SharedKeys.v22271, maskMove291), (EN.Certificate.SharedKeys.v24381,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), mark66, mark106, template413, [
       (EN.Certificate.SharedKeys.v22275, maskMove291), (EN.Certificate.SharedKeys.v24383,
       maskMove944)]⟩] (by checked_rfl)

end Representatives8032

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8064


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 107), mark66, mark107, template413, [
      (EN.Certificate.SharedKeys.v22272, maskMove291), (EN.Certificate.SharedKeys.v24366,
      maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), mark66, mark108, template413, [
       (EN.Certificate.SharedKeys.v22280, maskMove291), (EN.Certificate.SharedKeys.v24388,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), mark66, mark109, template413, [
       (EN.Certificate.SharedKeys.v22278, maskMove291), (EN.Certificate.SharedKeys.v24384,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), mark66, mark110, template413, [
       (EN.Certificate.SharedKeys.v22279, maskMove291), (EN.Certificate.SharedKeys.v24387,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), mark66, mark111, template413, [
       (EN.Certificate.SharedKeys.v22276, maskMove291), (EN.Certificate.SharedKeys.v24385,
       maskMove944)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), mark66, mark122, template414, [
       (EN.Certificate.SharedKeys.v24139, maskMove395), (EN.Certificate.SharedKeys.v24530,
       maskMove1030)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), mark66, mark123, template414, [
       (EN.Certificate.SharedKeys.v24140, maskMove397), (EN.Certificate.SharedKeys.v24531,
       maskMove1031)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), mark66, mark124, template414, [
       (EN.Certificate.SharedKeys.v24140, maskMove396), (EN.Certificate.SharedKeys.v24519,
       maskMove1030)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), mark66, mark125, template414, [
       (EN.Certificate.SharedKeys.v24137, maskMove395), (EN.Certificate.SharedKeys.v24535,
       maskMove1030)]⟩,
     ⟨(blockIndex 66), (blockIndex 126), mark66, mark126, template414, [
       (EN.Certificate.SharedKeys.v24143, maskMove395), (EN.Certificate.SharedKeys.v24533,
       maskMove1030)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), mark66, mark127, template415, [
       (EN.Certificate.SharedKeys.v22084, maskMove402), (EN.Certificate.SharedKeys.v24758,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), mark66, mark128, template415, [
       (EN.Certificate.SharedKeys.v22104, maskMove402), (EN.Certificate.SharedKeys.v24773,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 129), mark66, mark129, template415, [
       (EN.Certificate.SharedKeys.v22099, maskMove402), (EN.Certificate.SharedKeys.v24774,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), mark66, mark130, template415, [
       (EN.Certificate.SharedKeys.v22095, maskMove402), (EN.Certificate.SharedKeys.v24778,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), mark66, mark131, template415, [
       (EN.Certificate.SharedKeys.v22090, maskMove402), (EN.Certificate.SharedKeys.v24775,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), mark66, mark132, template415, [
       (EN.Certificate.SharedKeys.v22102, maskMove402), (EN.Certificate.SharedKeys.v24777,
       maskMove1034)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), mark66, mark133, template416, [
       (EN.Certificate.SharedKeys.v24179, maskMove405), (EN.Certificate.SharedKeys.v24813,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), mark66, mark134, template416, [
       (EN.Certificate.SharedKeys.v24201, maskMove405), (EN.Certificate.SharedKeys.v24828,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), mark66, mark135, template416, [
       (EN.Certificate.SharedKeys.v24203, maskMove405), (EN.Certificate.SharedKeys.v24829,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), mark66, mark136, template416, [
       (EN.Certificate.SharedKeys.v24197, maskMove405), (EN.Certificate.SharedKeys.v24804,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), mark66, mark137, template416, [
       (EN.Certificate.SharedKeys.v24192, maskMove405), (EN.Certificate.SharedKeys.v24833,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), mark66, mark138, template416, [
       (EN.Certificate.SharedKeys.v24186, maskMove405), (EN.Certificate.SharedKeys.v24830,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), mark66, mark139, template416, [
       (EN.Certificate.SharedKeys.v24204, maskMove405), (EN.Certificate.SharedKeys.v24832,
       maskMove1037)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), mark66, mark140, template417, [
       (EN.Certificate.SharedKeys.v24545, maskMove414), (EN.Certificate.SharedKeys.v24896,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), mark66, mark141, template417, [
       (EN.Certificate.SharedKeys.v24543, maskMove416), (EN.Certificate.SharedKeys.v24903,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), mark66, mark142, template417, [
       (EN.Certificate.SharedKeys.v24545, maskMove416), (EN.Certificate.SharedKeys.v24904,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), mark66, mark143, template417, [
       (EN.Certificate.SharedKeys.v24547, maskMove416), (EN.Certificate.SharedKeys.v24909,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), mark66, mark144, template417, [
       (EN.Certificate.SharedKeys.v24546, maskMove416), (EN.Certificate.SharedKeys.v24906,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), mark66, mark145, template417, [
       (EN.Certificate.SharedKeys.v24547, maskMove414), (EN.Certificate.SharedKeys.v24907,
       maskMove1047)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), mark66, mark146, template418, [
       (EN.Certificate.SharedKeys.v24572, maskMove419), (EN.Certificate.SharedKeys.v24951,
       maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), mark66, mark147, template418, [
       (EN.Certificate.SharedKeys.v24570, maskMove419), (EN.Certificate.SharedKeys.v24958,
       maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), mark66, mark148, template418, [
       (EN.Certificate.SharedKeys.v24573, maskMove419), (EN.Certificate.SharedKeys.v24959,
       maskMove1052)]⟩] (by checked_rfl)

end Representatives8064

namespace Representatives8096


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 149), mark66, mark149, template418, [
      (EN.Certificate.SharedKeys.v24563, maskMove419), (EN.Certificate.SharedKeys.v24934,
      maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), mark66, mark150, template418, [
       (EN.Certificate.SharedKeys.v24576, maskMove419), (EN.Certificate.SharedKeys.v24964,
       maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), mark66, mark151, template418, [
       (EN.Certificate.SharedKeys.v24574, maskMove419), (EN.Certificate.SharedKeys.v24961,
       maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), mark66, mark152, template418, [
       (EN.Certificate.SharedKeys.v24575, maskMove419), (EN.Certificate.SharedKeys.v24962,
       maskMove1052)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), mark66, mark153, template419, [
       (EN.Certificate.SharedKeys.v25156, maskMove427), (EN.Certificate.SharedKeys.v25373,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), mark66, mark154, template419, [
       (EN.Certificate.SharedKeys.v25155, maskMove427), (EN.Certificate.SharedKeys.v25380,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), mark66, mark155, template419, [
       (EN.Certificate.SharedKeys.v25158, maskMove427), (EN.Certificate.SharedKeys.v25381,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), mark66, mark156, template419, [
       (EN.Certificate.SharedKeys.v25163, maskMove427), (EN.Certificate.SharedKeys.v25385,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), mark66, mark157, template419, [
       (EN.Certificate.SharedKeys.v25159, maskMove427), (EN.Certificate.SharedKeys.v25368,
       maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 158), mark66, mark158, template419, [
       (EN.Certificate.SharedKeys.v25160, maskMove427), (EN.Certificate.SharedKeys.v25382,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 159), mark66, mark159, template419, [
       (EN.Certificate.SharedKeys.v25161, maskMove427), (EN.Certificate.SharedKeys.v25383,
       maskMove1060)]⟩,
     ⟨(blockIndex 66), (blockIndex 160), mark66, mark160, template420, [
       (EN.Certificate.SharedKeys.v25202, maskMove430), (EN.Certificate.SharedKeys.v25409,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 161), mark66, mark161, template420, [
       (EN.Certificate.SharedKeys.v25201, maskMove430), (EN.Certificate.SharedKeys.v25416,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 162), mark66, mark162, template420, [
       (EN.Certificate.SharedKeys.v25204, maskMove430), (EN.Certificate.SharedKeys.v25417,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 163), mark66, mark163, template420, [
       (EN.Certificate.SharedKeys.v25193, maskMove430), (EN.Certificate.SharedKeys.v25395,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 164), mark66, mark164, template420, [
       (EN.Certificate.SharedKeys.v25209, maskMove430), (EN.Certificate.SharedKeys.v25421,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 165), mark66, mark165, template420, [
       (EN.Certificate.SharedKeys.v25205, maskMove430), (EN.Certificate.SharedKeys.v25404,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 166), mark66, mark166, template420, [
       (EN.Certificate.SharedKeys.v25206, maskMove430), (EN.Certificate.SharedKeys.v25418,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 167), mark66, mark167, template420, [
       (EN.Certificate.SharedKeys.v25207, maskMove430), (EN.Certificate.SharedKeys.v25419,
       maskMove1063)]⟩,
     ⟨(blockIndex 66), (blockIndex 168), mark66, mark168, template421, [
       (EN.Certificate.SharedKeys.v24481, maskMove554), (EN.Certificate.SharedKeys.v25056,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 169), mark66, mark169, template421, [
       (EN.Certificate.SharedKeys.v24480, maskMove554), (EN.Certificate.SharedKeys.v25062,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 170), mark66, mark170, template421, [
       (EN.Certificate.SharedKeys.v24482, maskMove554), (EN.Certificate.SharedKeys.v25064,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 171), mark66, mark171, template421, [
       (EN.Certificate.SharedKeys.v24487, maskMove554), (EN.Certificate.SharedKeys.v25068,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 172), mark66, mark172, template421, [
       (EN.Certificate.SharedKeys.v24484, maskMove554), (EN.Certificate.SharedKeys.v25065,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 173), mark66, mark173, template421, [
       (EN.Certificate.SharedKeys.v24486, maskMove554), (EN.Certificate.SharedKeys.v25067,
       maskMove1238)]⟩,
     ⟨(blockIndex 66), (blockIndex 174), mark66, mark174, template422, [
       (EN.Certificate.SharedKeys.v24518, maskMove556), (EN.Certificate.SharedKeys.v25095,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 175), mark66, mark175, template422, [
       (EN.Certificate.SharedKeys.v24516, maskMove556), (EN.Certificate.SharedKeys.v25101,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 176), mark66, mark176, template422, [
       (EN.Certificate.SharedKeys.v24519, maskMove556), (EN.Certificate.SharedKeys.v25103,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 177), mark66, mark177, template422, [
       (EN.Certificate.SharedKeys.v24517, maskMove556), (EN.Certificate.SharedKeys.v25088,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 178), mark66, mark178, template422, [
       (EN.Certificate.SharedKeys.v24524, maskMove556), (EN.Certificate.SharedKeys.v25107,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 179), mark66, mark179, template422, [
       (EN.Certificate.SharedKeys.v24521, maskMove556), (EN.Certificate.SharedKeys.v25104,
       maskMove1241)]⟩,
     ⟨(blockIndex 66), (blockIndex 180), mark66, mark180, template422, [
       (EN.Certificate.SharedKeys.v24523, maskMove556), (EN.Certificate.SharedKeys.v25106,
       maskMove1241)]⟩] (by checked_rfl)

end Representatives8096

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8128


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 181), mark66, mark181, template423, [
      (EN.Certificate.SharedKeys.v24757, maskMove566), (EN.Certificate.SharedKeys.v25311,
      maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 182), mark66, mark182, template423, [
       (EN.Certificate.SharedKeys.v24765, maskMove566), (EN.Certificate.SharedKeys.v25318,
       maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 183), mark66, mark183, template423, [
       (EN.Certificate.SharedKeys.v24767, maskMove566), (EN.Certificate.SharedKeys.v25320,
       maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 184), mark66, mark184, template423, [
       (EN.Certificate.SharedKeys.v24771, maskMove566), (EN.Certificate.SharedKeys.v25324,
       maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 185), mark66, mark185, template423, [
       (EN.Certificate.SharedKeys.v24768, maskMove566), (EN.Certificate.SharedKeys.v25314,
       maskMove1250)]⟩,
     ⟨(blockIndex 66), (blockIndex 186), mark66, mark186, template423, [
       (EN.Certificate.SharedKeys.v24769, maskMove566), (EN.Certificate.SharedKeys.v25321,
       maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 187), mark66, mark187, template423, [
       (EN.Certificate.SharedKeys.v24770, maskMove566), (EN.Certificate.SharedKeys.v25323,
       maskMove1248)]⟩,
     ⟨(blockIndex 66), (blockIndex 188), mark66, mark188, template424, [
       (EN.Certificate.SharedKeys.v24812, maskMove571), (EN.Certificate.SharedKeys.v25340,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 189), mark66, mark189, template424, [
       (EN.Certificate.SharedKeys.v24820, maskMove571), (EN.Certificate.SharedKeys.v25347,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 190), mark66, mark190, template424, [
       (EN.Certificate.SharedKeys.v24822, maskMove571), (EN.Certificate.SharedKeys.v25349,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 191), mark66, mark191, template424, [
       (EN.Certificate.SharedKeys.v24803, maskMove571), (EN.Certificate.SharedKeys.v25335,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 192), mark66, mark192, template424, [
       (EN.Certificate.SharedKeys.v24826, maskMove571), (EN.Certificate.SharedKeys.v25353,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 193), mark66, mark193, template424, [
       (EN.Certificate.SharedKeys.v24823, maskMove571), (EN.Certificate.SharedKeys.v25343,
       maskMove1255)]⟩,
     ⟨(blockIndex 66), (blockIndex 194), mark66, mark194, template424, [
       (EN.Certificate.SharedKeys.v24824, maskMove571), (EN.Certificate.SharedKeys.v25350,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 195), mark66, mark195, template424, [
       (EN.Certificate.SharedKeys.v24825, maskMove571), (EN.Certificate.SharedKeys.v25352,
       maskMove1253)]⟩,
     ⟨(blockIndex 66), (blockIndex 196), mark66, mark196, template425, [
       (EN.Certificate.SharedKeys.v24887, maskMove607), (EN.Certificate.SharedKeys.v25430,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 197), mark66, mark197, template425, [
       (EN.Certificate.SharedKeys.v24886, maskMove607), (EN.Certificate.SharedKeys.v25428,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 198), mark66, mark198, template425, [
       (EN.Certificate.SharedKeys.v24889, maskMove607), (EN.Certificate.SharedKeys.v25431,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 199), mark66, mark199, template425, [
       (EN.Certificate.SharedKeys.v24894, maskMove607), (EN.Certificate.SharedKeys.v25436,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 200), mark66, mark200, template425, [
       (EN.Certificate.SharedKeys.v24891, maskMove607), (EN.Certificate.SharedKeys.v25432,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 201), mark66, mark201, template425, [
       (EN.Certificate.SharedKeys.v24890, maskMove607), (EN.Certificate.SharedKeys.v25433,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 202), mark66, mark202, template425, [
       (EN.Certificate.SharedKeys.v24892, maskMove607), (EN.Certificate.SharedKeys.v25435,
       maskMove1284)]⟩,
     ⟨(blockIndex 66), (blockIndex 203), mark66, mark203, template426, [
       (EN.Certificate.SharedKeys.v24942, maskMove610), (EN.Certificate.SharedKeys.v25459,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 204), mark66, mark204, template426, [
       (EN.Certificate.SharedKeys.v24941, maskMove610), (EN.Certificate.SharedKeys.v25457,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 205), mark66, mark205, template426, [
       (EN.Certificate.SharedKeys.v24944, maskMove610), (EN.Certificate.SharedKeys.v25460,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 206), mark66, mark206, template426, [
       (EN.Certificate.SharedKeys.v24932, maskMove610), (EN.Certificate.SharedKeys.v25452,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 207), mark66, mark207, template426, [
       (EN.Certificate.SharedKeys.v24949, maskMove610), (EN.Certificate.SharedKeys.v25465,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 208), mark66, mark208, template426, [
       (EN.Certificate.SharedKeys.v24946, maskMove610), (EN.Certificate.SharedKeys.v25461,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 209), mark66, mark209, template426, [
       (EN.Certificate.SharedKeys.v24945, maskMove610), (EN.Certificate.SharedKeys.v25462,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 210), mark66, mark210, template426, [
       (EN.Certificate.SharedKeys.v24947, maskMove610), (EN.Certificate.SharedKeys.v25464,
       maskMove1288)]⟩,
     ⟨(blockIndex 66), (blockIndex 211), mark66, mark211, template427, [
       (EN.Certificate.SharedKeys.v25363, maskMove617), (EN.Certificate.SharedKeys.v25513,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 212), mark66, mark212, template427, [
       (EN.Certificate.SharedKeys.v25362, maskMove617), (EN.Certificate.SharedKeys.v25517,
       maskMove1298)]⟩] (by checked_rfl)

end Representatives8128

namespace Representatives8160


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 213), mark66, mark213, template427, [
      (EN.Certificate.SharedKeys.v25365, maskMove617), (EN.Certificate.SharedKeys.v25519,
      maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 214), mark66, mark214, template427, [
       (EN.Certificate.SharedKeys.v25371, maskMove617), (EN.Certificate.SharedKeys.v25520,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 215), mark66, mark215, template427, [
       (EN.Certificate.SharedKeys.v25367, maskMove617), (EN.Certificate.SharedKeys.v25485,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 216), mark66, mark216, template427, [
       (EN.Certificate.SharedKeys.v25368, maskMove617), (EN.Certificate.SharedKeys.v25502,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 217), mark66, mark217, template427, [
       (EN.Certificate.SharedKeys.v25366, maskMove617), (EN.Certificate.SharedKeys.v25494,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 218), mark66, mark218, template427, [
       (EN.Certificate.SharedKeys.v25369, maskMove617), (EN.Certificate.SharedKeys.v25508,
       maskMove1298)]⟩,
     ⟨(blockIndex 66), (blockIndex 219), mark66, mark219, template428, [
       (EN.Certificate.SharedKeys.v25399, maskMove620), (EN.Certificate.SharedKeys.v25571,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 220), mark66, mark220, template428, [
       (EN.Certificate.SharedKeys.v25398, maskMove620), (EN.Certificate.SharedKeys.v25575,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 221), mark66, mark221, template428, [
       (EN.Certificate.SharedKeys.v25401, maskMove620), (EN.Certificate.SharedKeys.v25577,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 222), mark66, mark222, template428, [
       (EN.Certificate.SharedKeys.v25393, maskMove620), (EN.Certificate.SharedKeys.v25534,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 223), mark66, mark223, template428, [
       (EN.Certificate.SharedKeys.v25407, maskMove620), (EN.Certificate.SharedKeys.v25578,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 224), mark66, mark224, template428, [
       (EN.Certificate.SharedKeys.v25403, maskMove620), (EN.Certificate.SharedKeys.v25543,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 225), mark66, mark225, template428, [
       (EN.Certificate.SharedKeys.v25404, maskMove620), (EN.Certificate.SharedKeys.v25560,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 226), mark66, mark226, template428, [
       (EN.Certificate.SharedKeys.v25402, maskMove620), (EN.Certificate.SharedKeys.v25552,
       maskMove1302)]⟩,
     ⟨(blockIndex 66), (blockIndex 227), mark66, mark227, template428, [
       (EN.Certificate.SharedKeys.v25405, maskMove620), (EN.Certificate.SharedKeys.v25566,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), mark67, mark67, template407, [
       (EN.Certificate.SharedKeys.v16808, maskMove261), (EN.Certificate.SharedKeys.v21678,
       maskMove910)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), mark67, mark68, template407, [
       (EN.Certificate.SharedKeys.v16804, maskMove262), (EN.Certificate.SharedKeys.v21674,
       maskMove913)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), mark67, mark69, template407, [
       (EN.Certificate.SharedKeys.v16810, maskMove261), (EN.Certificate.SharedKeys.v21679,
       maskMove910)]⟩,
     ⟨(blockIndex 67), (blockIndex 70), mark67, mark70, template407, [
       (EN.Certificate.SharedKeys.v16809, maskMove262), (EN.Certificate.SharedKeys.v21680,
       maskMove911)]⟩,
     ⟨(blockIndex 67), (blockIndex 71), mark67, mark71, template408, [
       (EN.Certificate.SharedKeys.v18022, maskMove265), (EN.Certificate.SharedKeys.v21929,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), mark67, mark72, template408, [
       (EN.Certificate.SharedKeys.v18029, maskMove265), (EN.Certificate.SharedKeys.v21936,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), mark67, mark73, template408, [
       (EN.Certificate.SharedKeys.v18040, maskMove265), (EN.Certificate.SharedKeys.v21942,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 74), mark67, mark74, template408, [
       (EN.Certificate.SharedKeys.v18042, maskMove265), (EN.Certificate.SharedKeys.v21944,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 75), mark67, mark75, template408, [
       (EN.Certificate.SharedKeys.v18041, maskMove265), (EN.Certificate.SharedKeys.v21943,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 76), mark67, mark76, template408, [
       (EN.Certificate.SharedKeys.v18043, maskMove265), (EN.Certificate.SharedKeys.v21945,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 77), mark67, mark77, template409, [
       (EN.Certificate.SharedKeys.v18159, maskMove268), (EN.Certificate.SharedKeys.v21992,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 78), mark67, mark78, template409, [
       (EN.Certificate.SharedKeys.v18167, maskMove268), (EN.Certificate.SharedKeys.v22006,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 79), mark67, mark79, template409, [
       (EN.Certificate.SharedKeys.v18185, maskMove268), (EN.Certificate.SharedKeys.v22012,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 80), mark67, mark80, template409, [
       (EN.Certificate.SharedKeys.v18174, maskMove268), (EN.Certificate.SharedKeys.v21999,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 81), mark67, mark81, template409, [
       (EN.Certificate.SharedKeys.v18187, maskMove268), (EN.Certificate.SharedKeys.v22014,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 82), mark67, mark82, template409, [
       (EN.Certificate.SharedKeys.v18186, maskMove268), (EN.Certificate.SharedKeys.v22013,
       maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 83), mark67, mark83, template409, [
       (EN.Certificate.SharedKeys.v18188, maskMove268), (EN.Certificate.SharedKeys.v22015,
       maskMove920)]⟩] (by checked_rfl)

end Representatives8160

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8192


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 84), mark67, mark84, template410, [
      (EN.Certificate.SharedKeys.v18226, maskMove276), (EN.Certificate.SharedKeys.v22336,
      maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 85), mark67, mark85, template410, [
       (EN.Certificate.SharedKeys.v18219, maskMove276), (EN.Certificate.SharedKeys.v22329,
       maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 86), mark67, mark86, template410, [
       (EN.Certificate.SharedKeys.v18237, maskMove276), (EN.Certificate.SharedKeys.v22341,
       maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 87), mark67, mark87, template410, [
       (EN.Certificate.SharedKeys.v18241, maskMove276), (EN.Certificate.SharedKeys.v22343,
       maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 88), mark67, mark88, template410, [
       (EN.Certificate.SharedKeys.v18240, maskMove276), (EN.Certificate.SharedKeys.v22342,
       maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 89), mark67, mark89, template410, [
       (EN.Certificate.SharedKeys.v18238, maskMove276), (EN.Certificate.SharedKeys.v22344,
       maskMove929)]⟩,
     ⟨(blockIndex 67), (blockIndex 90), mark67, mark90, template411, [
       (EN.Certificate.SharedKeys.v18317, maskMove278), (EN.Certificate.SharedKeys.v22414,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 91), mark67, mark91, template411, [
       (EN.Certificate.SharedKeys.v18302, maskMove278), (EN.Certificate.SharedKeys.v22407,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 92), mark67, mark92, template411, [
       (EN.Certificate.SharedKeys.v18328, maskMove278), (EN.Certificate.SharedKeys.v22419,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 93), mark67, mark93, template411, [
       (EN.Certificate.SharedKeys.v18310, maskMove278), (EN.Certificate.SharedKeys.v22399,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 94), mark67, mark94, template411, [
       (EN.Certificate.SharedKeys.v18332, maskMove278), (EN.Certificate.SharedKeys.v22421,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 95), mark67, mark95, template411, [
       (EN.Certificate.SharedKeys.v18331, maskMove278), (EN.Certificate.SharedKeys.v22420,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 96), mark67, mark96, template411, [
       (EN.Certificate.SharedKeys.v18329, maskMove278), (EN.Certificate.SharedKeys.v22422,
       maskMove932)]⟩,
     ⟨(blockIndex 67), (blockIndex 97), mark67, mark97, template412, [
       (EN.Certificate.SharedKeys.v22192, maskMove289), (EN.Certificate.SharedKeys.v24327,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 98), mark67, mark98, template412, [
       (EN.Certificate.SharedKeys.v22184, maskMove289), (EN.Certificate.SharedKeys.v24335,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 99), mark67, mark99, template412, [
       (EN.Certificate.SharedKeys.v22205, maskMove289), (EN.Certificate.SharedKeys.v24342,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 100), mark67, mark100, template412, [
       (EN.Certificate.SharedKeys.v22210, maskMove289), (EN.Certificate.SharedKeys.v24346,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 101), mark67, mark101, template412, [
       (EN.Certificate.SharedKeys.v22208, maskMove289), (EN.Certificate.SharedKeys.v24343,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 102), mark67, mark102, template412, [
       (EN.Certificate.SharedKeys.v22209, maskMove289), (EN.Certificate.SharedKeys.v24345,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 103), mark67, mark103, template412, [
       (EN.Certificate.SharedKeys.v22206, maskMove289), (EN.Certificate.SharedKeys.v24344,
       maskMove940)]⟩,
     ⟨(blockIndex 67), (blockIndex 104), mark67, mark104, template413, [
       (EN.Certificate.SharedKeys.v22292, maskMove291), (EN.Certificate.SharedKeys.v24375,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 105), mark67, mark105, template413, [
       (EN.Certificate.SharedKeys.v22275, maskMove291), (EN.Certificate.SharedKeys.v24383,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 106), mark67, mark106, template413, [
       (EN.Certificate.SharedKeys.v22305, maskMove291), (EN.Certificate.SharedKeys.v24390,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 107), mark67, mark107, template413, [
       (EN.Certificate.SharedKeys.v22284, maskMove291), (EN.Certificate.SharedKeys.v24367,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 108), mark67, mark108, template413, [
       (EN.Certificate.SharedKeys.v22310, maskMove291), (EN.Certificate.SharedKeys.v24394,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), mark67, mark109, template413, [
       (EN.Certificate.SharedKeys.v22308, maskMove291), (EN.Certificate.SharedKeys.v24391,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 110), mark67, mark110, template413, [
       (EN.Certificate.SharedKeys.v22309, maskMove291), (EN.Certificate.SharedKeys.v24393,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), mark67, mark111, template413, [
       (EN.Certificate.SharedKeys.v22306, maskMove291), (EN.Certificate.SharedKeys.v24392,
       maskMove944)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), mark67, mark122, template414, [
       (EN.Certificate.SharedKeys.v24140, maskMove397), (EN.Certificate.SharedKeys.v24531,
       maskMove1031)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), mark67, mark124, template414, [
       (EN.Certificate.SharedKeys.v24141, maskMove397), (EN.Certificate.SharedKeys.v24520,
       maskMove1030)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), mark67, mark125, template414, [
       (EN.Certificate.SharedKeys.v24137, maskMove397), (EN.Certificate.SharedKeys.v24535,
       maskMove1031)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), mark67, mark126, template414, [
       (EN.Certificate.SharedKeys.v24142, maskMove397), (EN.Certificate.SharedKeys.v24534,
       maskMove1031)]⟩] (by checked_rfl)

end Representatives8192

namespace Representatives8224


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 127), mark67, mark127, template415, [
      (EN.Certificate.SharedKeys.v22082, maskMove402), (EN.Certificate.SharedKeys.v24759,
      maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), mark67, mark128, template415, [
       (EN.Certificate.SharedKeys.v22099, maskMove402), (EN.Certificate.SharedKeys.v24774,
       maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 129), mark67, mark129, template415, [
       (EN.Certificate.SharedKeys.v22097, maskMove402), (EN.Certificate.SharedKeys.v24780,
       maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 130), mark67, mark130, template415, [
       (EN.Certificate.SharedKeys.v22093, maskMove402), (EN.Certificate.SharedKeys.v24784,
       maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), mark67, mark131, template415, [
       (EN.Certificate.SharedKeys.v22088, maskMove402), (EN.Certificate.SharedKeys.v24781,
       maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), mark67, mark132, template415, [
       (EN.Certificate.SharedKeys.v22098, maskMove402), (EN.Certificate.SharedKeys.v24783,
       maskMove1034)]⟩,
     ⟨(blockIndex 67), (blockIndex 133), mark67, mark133, template416, [
       (EN.Certificate.SharedKeys.v24180, maskMove405), (EN.Certificate.SharedKeys.v24814,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), mark67, mark134, template416, [
       (EN.Certificate.SharedKeys.v24203, maskMove405), (EN.Certificate.SharedKeys.v24829,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), mark67, mark135, template416, [
       (EN.Certificate.SharedKeys.v24206, maskMove405), (EN.Certificate.SharedKeys.v24835,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), mark67, mark136, template416, [
       (EN.Certificate.SharedKeys.v24198, maskMove405), (EN.Certificate.SharedKeys.v24805,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), mark67, mark137, template416, [
       (EN.Certificate.SharedKeys.v24193, maskMove405), (EN.Certificate.SharedKeys.v24839,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), mark67, mark138, template416, [
       (EN.Certificate.SharedKeys.v24187, maskMove405), (EN.Certificate.SharedKeys.v24836,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), mark67, mark139, template416, [
       (EN.Certificate.SharedKeys.v24207, maskMove405), (EN.Certificate.SharedKeys.v24838,
       maskMove1037)]⟩,
     ⟨(blockIndex 67), (blockIndex 140), mark67, mark140, template417, [
       (EN.Certificate.SharedKeys.v24550, maskMove416), (EN.Certificate.SharedKeys.v24897,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), mark67, mark141, template417, [
       (EN.Certificate.SharedKeys.v24545, maskMove416), (EN.Certificate.SharedKeys.v24904,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 142), mark67, mark142, template417, [
       (EN.Certificate.SharedKeys.v24549, maskMove416), (EN.Certificate.SharedKeys.v24910,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), mark67, mark143, template417, [
       (EN.Certificate.SharedKeys.v24552, maskMove416), (EN.Certificate.SharedKeys.v24915,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), mark67, mark144, template417, [
       (EN.Certificate.SharedKeys.v24551, maskMove416), (EN.Certificate.SharedKeys.v24912,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), mark67, mark145, template417, [
       (EN.Certificate.SharedKeys.v24553, maskMove416), (EN.Certificate.SharedKeys.v24913,
       maskMove1047)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), mark67, mark146, template418, [
       (EN.Certificate.SharedKeys.v24579, maskMove419), (EN.Certificate.SharedKeys.v24952,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), mark67, mark147, template418, [
       (EN.Certificate.SharedKeys.v24573, maskMove419), (EN.Certificate.SharedKeys.v24959,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), mark67, mark148, template418, [
       (EN.Certificate.SharedKeys.v24584, maskMove419), (EN.Certificate.SharedKeys.v24965,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), mark67, mark149, template418, [
       (EN.Certificate.SharedKeys.v24565, maskMove419), (EN.Certificate.SharedKeys.v24935,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 150), mark67, mark150, template418, [
       (EN.Certificate.SharedKeys.v24587, maskMove419), (EN.Certificate.SharedKeys.v24970,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), mark67, mark151, template418, [
       (EN.Certificate.SharedKeys.v24585, maskMove419), (EN.Certificate.SharedKeys.v24967,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), mark67, mark152, template418, [
       (EN.Certificate.SharedKeys.v24586, maskMove419), (EN.Certificate.SharedKeys.v24968,
       maskMove1052)]⟩,
     ⟨(blockIndex 67), (blockIndex 153), mark67, mark153, template419, [
       (EN.Certificate.SharedKeys.v25165, maskMove427), (EN.Certificate.SharedKeys.v25374,
       maskMove1060)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), mark67, mark154, template419, [
       (EN.Certificate.SharedKeys.v25158, maskMove427), (EN.Certificate.SharedKeys.v25381,
       maskMove1060)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), mark67, mark155, template419, [
       (EN.Certificate.SharedKeys.v25171, maskMove427), (EN.Certificate.SharedKeys.v25386,
       maskMove1060)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), mark67, mark156, template419, [
       (EN.Certificate.SharedKeys.v25176, maskMove427), (EN.Certificate.SharedKeys.v25389,
       maskMove1060)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), mark67, mark157, template419, [
       (EN.Certificate.SharedKeys.v25172, maskMove427), (EN.Certificate.SharedKeys.v25369,
       maskMove1061)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), mark67, mark158, template419, [
       (EN.Certificate.SharedKeys.v25173, maskMove427), (EN.Certificate.SharedKeys.v25383,
       maskMove1061)]⟩] (by checked_rfl)

end Representatives8224

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8256


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 159), mark67, mark159, template419, [
      (EN.Certificate.SharedKeys.v25174, maskMove427), (EN.Certificate.SharedKeys.v25387,
      maskMove1060)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), mark67, mark160, template420, [
       (EN.Certificate.SharedKeys.v25211, maskMove430), (EN.Certificate.SharedKeys.v25410,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), mark67, mark161, template420, [
       (EN.Certificate.SharedKeys.v25204, maskMove430), (EN.Certificate.SharedKeys.v25417,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), mark67, mark162, template420, [
       (EN.Certificate.SharedKeys.v25217, maskMove430), (EN.Certificate.SharedKeys.v25422,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), mark67, mark163, template420, [
       (EN.Certificate.SharedKeys.v25195, maskMove430), (EN.Certificate.SharedKeys.v25396,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), mark67, mark164, template420, [
       (EN.Certificate.SharedKeys.v25222, maskMove430), (EN.Certificate.SharedKeys.v25425,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 165), mark67, mark165, template420, [
       (EN.Certificate.SharedKeys.v25218, maskMove430), (EN.Certificate.SharedKeys.v25405,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), mark67, mark166, template420, [
       (EN.Certificate.SharedKeys.v25219, maskMove430), (EN.Certificate.SharedKeys.v25419,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), mark67, mark167, template420, [
       (EN.Certificate.SharedKeys.v25220, maskMove430), (EN.Certificate.SharedKeys.v25423,
       maskMove1063)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), mark67, mark168, template421, [
       (EN.Certificate.SharedKeys.v24489, maskMove554), (EN.Certificate.SharedKeys.v25057,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), mark67, mark169, template421, [
       (EN.Certificate.SharedKeys.v24482, maskMove554), (EN.Certificate.SharedKeys.v25064,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), mark67, mark170, template421, [
       (EN.Certificate.SharedKeys.v24495, maskMove554), (EN.Certificate.SharedKeys.v25070,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), mark67, mark171, template421, [
       (EN.Certificate.SharedKeys.v24500, maskMove554), (EN.Certificate.SharedKeys.v25073,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 172), mark67, mark172, template421, [
       (EN.Certificate.SharedKeys.v24497, maskMove554), (EN.Certificate.SharedKeys.v25071,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 173), mark67, mark173, template421, [
       (EN.Certificate.SharedKeys.v24499, maskMove554), (EN.Certificate.SharedKeys.v25072,
       maskMove1238)]⟩,
     ⟨(blockIndex 67), (blockIndex 174), mark67, mark174, template422, [
       (EN.Certificate.SharedKeys.v24526, maskMove556), (EN.Certificate.SharedKeys.v25096,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 175), mark67, mark175, template422, [
       (EN.Certificate.SharedKeys.v24519, maskMove556), (EN.Certificate.SharedKeys.v25103,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 176), mark67, mark176, template422, [
       (EN.Certificate.SharedKeys.v24530, maskMove556), (EN.Certificate.SharedKeys.v25109,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 177), mark67, mark177, template422, [
       (EN.Certificate.SharedKeys.v24520, maskMove557), (EN.Certificate.SharedKeys.v25089,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 178), mark67, mark178, template422, [
       (EN.Certificate.SharedKeys.v24535, maskMove556), (EN.Certificate.SharedKeys.v25112,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 179), mark67, mark179, template422, [
       (EN.Certificate.SharedKeys.v24532, maskMove556), (EN.Certificate.SharedKeys.v25110,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 180), mark67, mark180, template422, [
       (EN.Certificate.SharedKeys.v24534, maskMove556), (EN.Certificate.SharedKeys.v25111,
       maskMove1241)]⟩,
     ⟨(blockIndex 67), (blockIndex 181), mark67, mark181, template423, [
       (EN.Certificate.SharedKeys.v24759, maskMove566), (EN.Certificate.SharedKeys.v25312,
       maskMove1248)]⟩,
     ⟨(blockIndex 67), (blockIndex 182), mark67, mark182, template423, [
       (EN.Certificate.SharedKeys.v24767, maskMove566), (EN.Certificate.SharedKeys.v25320,
       maskMove1248)]⟩,
     ⟨(blockIndex 67), (blockIndex 183), mark67, mark183, template423, [
       (EN.Certificate.SharedKeys.v24780, maskMove566), (EN.Certificate.SharedKeys.v25326,
       maskMove1248)]⟩,
     ⟨(blockIndex 67), (blockIndex 184), mark67, mark184, template423, [
       (EN.Certificate.SharedKeys.v24784, maskMove566), (EN.Certificate.SharedKeys.v25328,
       maskMove1248)]⟩,
     ⟨(blockIndex 67), (blockIndex 185), mark67, mark185, template423, [
       (EN.Certificate.SharedKeys.v24781, maskMove566), (EN.Certificate.SharedKeys.v25315,
       maskMove1250)]⟩,
     ⟨(blockIndex 67), (blockIndex 186), mark67, mark186, template423, [
       (EN.Certificate.SharedKeys.v24782, maskMove566), (EN.Certificate.SharedKeys.v25323,
       maskMove1250)]⟩,
     ⟨(blockIndex 67), (blockIndex 187), mark67, mark187, template423, [
       (EN.Certificate.SharedKeys.v24783, maskMove566), (EN.Certificate.SharedKeys.v25327,
       maskMove1248)]⟩,
     ⟨(blockIndex 67), (blockIndex 188), mark67, mark188, template424, [
       (EN.Certificate.SharedKeys.v24814, maskMove571), (EN.Certificate.SharedKeys.v25341,
       maskMove1253)]⟩,
     ⟨(blockIndex 67), (blockIndex 189), mark67, mark189, template424, [
       (EN.Certificate.SharedKeys.v24822, maskMove571), (EN.Certificate.SharedKeys.v25349,
       maskMove1253)]⟩,
     ⟨(blockIndex 67), (blockIndex 190), mark67, mark190, template424, [
       (EN.Certificate.SharedKeys.v24835, maskMove571), (EN.Certificate.SharedKeys.v25355,
       maskMove1253)]⟩] (by checked_rfl)

end Representatives8256

namespace Representatives8288


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 191), mark67, mark191, template424, [
      (EN.Certificate.SharedKeys.v24805, maskMove571), (EN.Certificate.SharedKeys.v25336,
      maskMove1253)]⟩,
     ⟨(blockIndex 67), (blockIndex 192), mark67, mark192, template424, [
       (EN.Certificate.SharedKeys.v24839, maskMove571), (EN.Certificate.SharedKeys.v25357,
       maskMove1253)]⟩,
     ⟨(blockIndex 67), (blockIndex 193), mark67, mark193, template424, [
       (EN.Certificate.SharedKeys.v24836, maskMove571), (EN.Certificate.SharedKeys.v25344,
       maskMove1255)]⟩,
     ⟨(blockIndex 67), (blockIndex 194), mark67, mark194, template424, [
       (EN.Certificate.SharedKeys.v24837, maskMove571), (EN.Certificate.SharedKeys.v25352,
       maskMove1255)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), mark67, mark195, template424, [
       (EN.Certificate.SharedKeys.v24838, maskMove571), (EN.Certificate.SharedKeys.v25356,
       maskMove1253)]⟩,
     ⟨(blockIndex 67), (blockIndex 196), mark67, mark196, template425, [
       (EN.Certificate.SharedKeys.v24897, maskMove607), (EN.Certificate.SharedKeys.v25439,
       maskMove1284)]⟩,
     ⟨(blockIndex 67), (blockIndex 197), mark67, mark197, template425, [
       (EN.Certificate.SharedKeys.v24889, maskMove607), (EN.Certificate.SharedKeys.v25431,
       maskMove1284)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), mark67, mark198, template425, [
       (EN.Certificate.SharedKeys.v24910, maskMove607), (EN.Certificate.SharedKeys.v25444,
       maskMove1284)]⟩,
     ⟨(blockIndex 67), (blockIndex 199), mark67, mark199, template425, [
       (EN.Certificate.SharedKeys.v24915, maskMove607), (EN.Certificate.SharedKeys.v25446,
       maskMove1284)]⟩,
     ⟨(blockIndex 67), (blockIndex 200), mark67, mark200, template425, [
       (EN.Certificate.SharedKeys.v24912, maskMove607), (EN.Certificate.SharedKeys.v25441,
       maskMove1286)]⟩,
     ⟨(blockIndex 67), (blockIndex 201), mark67, mark201, template425, [
       (EN.Certificate.SharedKeys.v24911, maskMove607), (EN.Certificate.SharedKeys.v25435,
       maskMove1286)]⟩,
     ⟨(blockIndex 67), (blockIndex 202), mark67, mark202, template425, [
       (EN.Certificate.SharedKeys.v24913, maskMove607), (EN.Certificate.SharedKeys.v25445,
       maskMove1284)]⟩,
     ⟨(blockIndex 67), (blockIndex 203), mark67, mark203, template426, [
       (EN.Certificate.SharedKeys.v24952, maskMove610), (EN.Certificate.SharedKeys.v25468,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), mark67, mark204, template426, [
       (EN.Certificate.SharedKeys.v24944, maskMove610), (EN.Certificate.SharedKeys.v25460,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), mark67, mark205, template426, [
       (EN.Certificate.SharedKeys.v24965, maskMove610), (EN.Certificate.SharedKeys.v25473,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 206), mark67, mark206, template426, [
       (EN.Certificate.SharedKeys.v24935, maskMove610), (EN.Certificate.SharedKeys.v25454,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), mark67, mark207, template426, [
       (EN.Certificate.SharedKeys.v24970, maskMove610), (EN.Certificate.SharedKeys.v25475,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), mark67, mark208, template426, [
       (EN.Certificate.SharedKeys.v24967, maskMove610), (EN.Certificate.SharedKeys.v25470,
       maskMove1290)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), mark67, mark209, template426, [
       (EN.Certificate.SharedKeys.v24966, maskMove610), (EN.Certificate.SharedKeys.v25464,
       maskMove1290)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), mark67, mark210, template426, [
       (EN.Certificate.SharedKeys.v24968, maskMove610), (EN.Certificate.SharedKeys.v25474,
       maskMove1288)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), mark67, mark211, template427, [
       (EN.Certificate.SharedKeys.v25374, maskMove617), (EN.Certificate.SharedKeys.v25514,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), mark67, mark212, template427, [
       (EN.Certificate.SharedKeys.v25365, maskMove617), (EN.Certificate.SharedKeys.v25519,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), mark67, mark213, template427, [
       (EN.Certificate.SharedKeys.v25386, maskMove617), (EN.Certificate.SharedKeys.v25522,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 214), mark67, mark214, template427, [
       (EN.Certificate.SharedKeys.v25389, maskMove617), (EN.Certificate.SharedKeys.v25523,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), mark67, mark215, template427, [
       (EN.Certificate.SharedKeys.v25369, maskMove618), (EN.Certificate.SharedKeys.v25486,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), mark67, mark216, template427, [
       (EN.Certificate.SharedKeys.v25383, maskMove618), (EN.Certificate.SharedKeys.v25503,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 217), mark67, mark217, template427, [
       (EN.Certificate.SharedKeys.v25377, maskMove618), (EN.Certificate.SharedKeys.v25496,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), mark67, mark218, template427, [
       (EN.Certificate.SharedKeys.v25387, maskMove617), (EN.Certificate.SharedKeys.v25509,
       maskMove1298)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), mark67, mark219, template428, [
       (EN.Certificate.SharedKeys.v25410, maskMove620), (EN.Certificate.SharedKeys.v25572,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), mark67, mark220, template428, [
       (EN.Certificate.SharedKeys.v25401, maskMove620), (EN.Certificate.SharedKeys.v25577,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), mark67, mark221, template428, [
       (EN.Certificate.SharedKeys.v25422, maskMove620), (EN.Certificate.SharedKeys.v25580,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), mark67, mark222, template428, [
       (EN.Certificate.SharedKeys.v25396, maskMove620), (EN.Certificate.SharedKeys.v25535,
       maskMove1302)]⟩] (by checked_rfl)

end Representatives8288

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8320


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 223), mark67, mark223, template428, [
      (EN.Certificate.SharedKeys.v25425, maskMove620), (EN.Certificate.SharedKeys.v25581,
      maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), mark67, mark224, template428, [
       (EN.Certificate.SharedKeys.v25405, maskMove621), (EN.Certificate.SharedKeys.v25544,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), mark67, mark225, template428, [
       (EN.Certificate.SharedKeys.v25419, maskMove621), (EN.Certificate.SharedKeys.v25561,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), mark67, mark226, template428, [
       (EN.Certificate.SharedKeys.v25413, maskMove621), (EN.Certificate.SharedKeys.v25554,
       maskMove1302)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), mark67, mark227, template428, [
       (EN.Certificate.SharedKeys.v25423, maskMove620), (EN.Certificate.SharedKeys.v25567,
       maskMove1302)]⟩,
     ⟨(blockIndex 68), (blockIndex 68), mark68, mark68, template407, [
       (EN.Certificate.SharedKeys.v16803, maskMove261), (EN.Certificate.SharedKeys.v21673,
       maskMove914)]⟩,
     ⟨(blockIndex 68), (blockIndex 69), mark68, mark69, template407, [
       (EN.Certificate.SharedKeys.v16807, maskMove261), (EN.Certificate.SharedKeys.v21675,
       maskMove912)]⟩,
     ⟨(blockIndex 68), (blockIndex 70), mark68, mark70, template407, [
       (EN.Certificate.SharedKeys.v16806, maskMove261), (EN.Certificate.SharedKeys.v21677,
       maskMove912)]⟩,
     ⟨(blockIndex 68), (blockIndex 71), mark68, mark71, template408, [
       (EN.Certificate.SharedKeys.v18021, maskMove265), (EN.Certificate.SharedKeys.v21928,
       maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 72), mark68, mark72, template408, [
       (EN.Certificate.SharedKeys.v18028, maskMove265), (EN.Certificate.SharedKeys.v21935,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 73), mark68, mark73, template408, [
       (EN.Certificate.SharedKeys.v18035, maskMove265), (EN.Certificate.SharedKeys.v21936,
       maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 74), mark68, mark74, template408, [
       (EN.Certificate.SharedKeys.v18037, maskMove265), (EN.Certificate.SharedKeys.v21938,
       maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 75), mark68, mark75, template408, [
       (EN.Certificate.SharedKeys.v18036, maskMove265), (EN.Certificate.SharedKeys.v21937,
       maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 76), mark68, mark76, template408, [
       (EN.Certificate.SharedKeys.v18038, maskMove265), (EN.Certificate.SharedKeys.v21940,
       maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 77), mark68, mark77, template409, [
       (EN.Certificate.SharedKeys.v18158, maskMove268), (EN.Certificate.SharedKeys.v21991,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 78), mark68, mark78, template409, [
       (EN.Certificate.SharedKeys.v18166, maskMove268), (EN.Certificate.SharedKeys.v22005,
       maskMove920)]⟩,
     ⟨(blockIndex 68), (blockIndex 79), mark68, mark79, template409, [
       (EN.Certificate.SharedKeys.v18180, maskMove268), (EN.Certificate.SharedKeys.v22006,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 80), mark68, mark80, template409, [
       (EN.Certificate.SharedKeys.v18173, maskMove268), (EN.Certificate.SharedKeys.v21998,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 81), mark68, mark81, template409, [
       (EN.Certificate.SharedKeys.v18182, maskMove268), (EN.Certificate.SharedKeys.v22008,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 82), mark68, mark82, template409, [
       (EN.Certificate.SharedKeys.v18181, maskMove268), (EN.Certificate.SharedKeys.v22007,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 83), mark68, mark83, template409, [
       (EN.Certificate.SharedKeys.v18183, maskMove268), (EN.Certificate.SharedKeys.v22010,
       maskMove921)]⟩,
     ⟨(blockIndex 68), (blockIndex 84), mark68, mark84, template410, [
       (EN.Certificate.SharedKeys.v18225, maskMove276), (EN.Certificate.SharedKeys.v22328,
       maskMove930)]⟩,
     ⟨(blockIndex 68), (blockIndex 85), mark68, mark85, template410, [
       (EN.Certificate.SharedKeys.v18218, maskMove276), (EN.Certificate.SharedKeys.v22327,
       maskMove929)]⟩,
     ⟨(blockIndex 68), (blockIndex 86), mark68, mark86, template410, [
       (EN.Certificate.SharedKeys.v18232, maskMove276), (EN.Certificate.SharedKeys.v22329,
       maskMove930)]⟩,
     ⟨(blockIndex 68), (blockIndex 87), mark68, mark87, template410, [
       (EN.Certificate.SharedKeys.v18236, maskMove276), (EN.Certificate.SharedKeys.v22331,
       maskMove930)]⟩,
     ⟨(blockIndex 68), (blockIndex 88), mark68, mark88, template410, [
       (EN.Certificate.SharedKeys.v18235, maskMove276), (EN.Certificate.SharedKeys.v22330,
       maskMove930)]⟩,
     ⟨(blockIndex 68), (blockIndex 89), mark68, mark89, template410, [
       (EN.Certificate.SharedKeys.v18233, maskMove276), (EN.Certificate.SharedKeys.v22333,
       maskMove930)]⟩,
     ⟨(blockIndex 68), (blockIndex 90), mark68, mark90, template411, [
       (EN.Certificate.SharedKeys.v18316, maskMove278), (EN.Certificate.SharedKeys.v22406,
       maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 91), mark68, mark91, template411, [
       (EN.Certificate.SharedKeys.v18301, maskMove278), (EN.Certificate.SharedKeys.v22405,
       maskMove932)]⟩,
     ⟨(blockIndex 68), (blockIndex 92), mark68, mark92, template411, [
       (EN.Certificate.SharedKeys.v18323, maskMove278), (EN.Certificate.SharedKeys.v22407,
       maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 93), mark68, mark93, template411, [
       (EN.Certificate.SharedKeys.v18309, maskMove278), (EN.Certificate.SharedKeys.v22397,
       maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 94), mark68, mark94, template411, [
       (EN.Certificate.SharedKeys.v18327, maskMove278), (EN.Certificate.SharedKeys.v22409,
       maskMove933)]⟩] (by checked_rfl)

end Representatives8320

namespace Representatives8352


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 95), mark68, mark95, template411, [
      (EN.Certificate.SharedKeys.v18326, maskMove278), (EN.Certificate.SharedKeys.v22408,
      maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 96), mark68, mark96, template411, [
       (EN.Certificate.SharedKeys.v18324, maskMove278), (EN.Certificate.SharedKeys.v22411,
       maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 97), mark68, mark97, template412, [
       (EN.Certificate.SharedKeys.v22191, maskMove289), (EN.Certificate.SharedKeys.v24326,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 98), mark68, mark98, template412, [
       (EN.Certificate.SharedKeys.v22183, maskMove289), (EN.Certificate.SharedKeys.v24334,
       maskMove940)]⟩,
     ⟨(blockIndex 68), (blockIndex 99), mark68, mark99, template412, [
       (EN.Certificate.SharedKeys.v22199, maskMove289), (EN.Certificate.SharedKeys.v24335,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 100), mark68, mark100, template412, [
       (EN.Certificate.SharedKeys.v22204, maskMove289), (EN.Certificate.SharedKeys.v24340,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 101), mark68, mark101, template412, [
       (EN.Certificate.SharedKeys.v22202, maskMove289), (EN.Certificate.SharedKeys.v24336,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 102), mark68, mark102, template412, [
       (EN.Certificate.SharedKeys.v22203, maskMove289), (EN.Certificate.SharedKeys.v24339,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 103), mark68, mark103, template412, [
       (EN.Certificate.SharedKeys.v22200, maskMove289), (EN.Certificate.SharedKeys.v24338,
       maskMove941)]⟩,
     ⟨(blockIndex 68), (blockIndex 104), mark68, mark104, template413, [
       (EN.Certificate.SharedKeys.v22291, maskMove291), (EN.Certificate.SharedKeys.v24374,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 105), mark68, mark105, template413, [
       (EN.Certificate.SharedKeys.v22274, maskMove291), (EN.Certificate.SharedKeys.v24382,
       maskMove944)]⟩,
     ⟨(blockIndex 68), (blockIndex 106), mark68, mark106, template413, [
       (EN.Certificate.SharedKeys.v22299, maskMove291), (EN.Certificate.SharedKeys.v24383,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 107), mark68, mark107, template413, [
       (EN.Certificate.SharedKeys.v22283, maskMove291), (EN.Certificate.SharedKeys.v24366,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 108), mark68, mark108, template413, [
       (EN.Certificate.SharedKeys.v22304, maskMove291), (EN.Certificate.SharedKeys.v24388,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 109), mark68, mark109, template413, [
       (EN.Certificate.SharedKeys.v22302, maskMove291), (EN.Certificate.SharedKeys.v24384,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 110), mark68, mark110, template413, [
       (EN.Certificate.SharedKeys.v22303, maskMove291), (EN.Certificate.SharedKeys.v24387,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 111), mark68, mark111, template413, [
       (EN.Certificate.SharedKeys.v22300, maskMove291), (EN.Certificate.SharedKeys.v24386,
       maskMove945)]⟩,
     ⟨(blockIndex 68), (blockIndex 124), mark68, mark124, template414, [
       (EN.Certificate.SharedKeys.v24140, maskMove400), (EN.Certificate.SharedKeys.v24517,
       maskMove1031)]⟩,
     ⟨(blockIndex 68), (blockIndex 125), mark68, mark125, template414, [
       (EN.Certificate.SharedKeys.v24137, maskMove399), (EN.Certificate.SharedKeys.v24524,
       maskMove1031)]⟩,
     ⟨(blockIndex 68), (blockIndex 126), mark68, mark126, template414, [
       (EN.Certificate.SharedKeys.v24143, maskMove399), (EN.Certificate.SharedKeys.v24523,
       maskMove1031)]⟩,
     ⟨(blockIndex 68), (blockIndex 127), mark68, mark127, template415, [
       (EN.Certificate.SharedKeys.v22084, maskMove403), (EN.Certificate.SharedKeys.v24757,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 128), mark68, mark128, template415, [
       (EN.Certificate.SharedKeys.v22105, maskMove402), (EN.Certificate.SharedKeys.v24766,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 129), mark68, mark129, template415, [
       (EN.Certificate.SharedKeys.v22099, maskMove403), (EN.Certificate.SharedKeys.v24767,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 130), mark68, mark130, template415, [
       (EN.Certificate.SharedKeys.v22095, maskMove403), (EN.Certificate.SharedKeys.v24771,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 131), mark68, mark131, template415, [
       (EN.Certificate.SharedKeys.v22090, maskMove403), (EN.Certificate.SharedKeys.v24768,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 132), mark68, mark132, template415, [
       (EN.Certificate.SharedKeys.v22102, maskMove403), (EN.Certificate.SharedKeys.v24770,
       maskMove1034)]⟩,
     ⟨(blockIndex 68), (blockIndex 133), mark68, mark133, template416, [
       (EN.Certificate.SharedKeys.v24179, maskMove406), (EN.Certificate.SharedKeys.v24812,
       maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 134), mark68, mark134, template416, [
       (EN.Certificate.SharedKeys.v24202, maskMove405), (EN.Certificate.SharedKeys.v24821,
       maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 135), mark68, mark135, template416, [
       (EN.Certificate.SharedKeys.v24203, maskMove406), (EN.Certificate.SharedKeys.v24822,
       maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 136), mark68, mark136, template416, [
       (EN.Certificate.SharedKeys.v24197, maskMove406), (EN.Certificate.SharedKeys.v24803,
       maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 137), mark68, mark137, template416, [
       (EN.Certificate.SharedKeys.v24192, maskMove406), (EN.Certificate.SharedKeys.v24826,
       maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 138), mark68, mark138, template416, [
       (EN.Certificate.SharedKeys.v24186, maskMove406), (EN.Certificate.SharedKeys.v24823,
       maskMove1037)]⟩] (by checked_rfl)

end Representatives8352

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8384


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 139), mark68, mark139, template416, [
      (EN.Certificate.SharedKeys.v24204, maskMove406), (EN.Certificate.SharedKeys.v24825,
      maskMove1037)]⟩,
     ⟨(blockIndex 68), (blockIndex 140), mark68, mark140, template417, [
       (EN.Certificate.SharedKeys.v24545, maskMove415), (EN.Certificate.SharedKeys.v24887,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 141), mark68, mark141, template417, [
       (EN.Certificate.SharedKeys.v24544, maskMove416), (EN.Certificate.SharedKeys.v24888,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 142), mark68, mark142, template417, [
       (EN.Certificate.SharedKeys.v24545, maskMove417), (EN.Certificate.SharedKeys.v24889,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 143), mark68, mark143, template417, [
       (EN.Certificate.SharedKeys.v24547, maskMove417), (EN.Certificate.SharedKeys.v24894,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 144), mark68, mark144, template417, [
       (EN.Certificate.SharedKeys.v24546, maskMove417), (EN.Certificate.SharedKeys.v24891,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 145), mark68, mark145, template417, [
       (EN.Certificate.SharedKeys.v24547, maskMove415), (EN.Certificate.SharedKeys.v24892,
       maskMove1047)]⟩,
     ⟨(blockIndex 68), (blockIndex 146), mark68, mark146, template418, [
       (EN.Certificate.SharedKeys.v24572, maskMove420), (EN.Certificate.SharedKeys.v24942,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 147), mark68, mark147, template418, [
       (EN.Certificate.SharedKeys.v24571, maskMove419), (EN.Certificate.SharedKeys.v24943,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 148), mark68, mark148, template418, [
       (EN.Certificate.SharedKeys.v24573, maskMove420), (EN.Certificate.SharedKeys.v24944,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 149), mark68, mark149, template418, [
       (EN.Certificate.SharedKeys.v24563, maskMove420), (EN.Certificate.SharedKeys.v24932,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 150), mark68, mark150, template418, [
       (EN.Certificate.SharedKeys.v24576, maskMove420), (EN.Certificate.SharedKeys.v24949,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 151), mark68, mark151, template418, [
       (EN.Certificate.SharedKeys.v24574, maskMove420), (EN.Certificate.SharedKeys.v24946,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 152), mark68, mark152, template418, [
       (EN.Certificate.SharedKeys.v24575, maskMove420), (EN.Certificate.SharedKeys.v24947,
       maskMove1052)]⟩,
     ⟨(blockIndex 68), (blockIndex 153), mark68, mark153, template419, [
       (EN.Certificate.SharedKeys.v25156, maskMove428), (EN.Certificate.SharedKeys.v25363,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 154), mark68, mark154, template419, [
       (EN.Certificate.SharedKeys.v25157, maskMove427), (EN.Certificate.SharedKeys.v25364,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 155), mark68, mark155, template419, [
       (EN.Certificate.SharedKeys.v25158, maskMove428), (EN.Certificate.SharedKeys.v25365,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 156), mark68, mark156, template419, [
       (EN.Certificate.SharedKeys.v25163, maskMove428), (EN.Certificate.SharedKeys.v25371,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 157), mark68, mark157, template419, [
       (EN.Certificate.SharedKeys.v25159, maskMove428), (EN.Certificate.SharedKeys.v25367,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 158), mark68, mark158, template419, [
       (EN.Certificate.SharedKeys.v25160, maskMove428), (EN.Certificate.SharedKeys.v25368,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 159), mark68, mark159, template419, [
       (EN.Certificate.SharedKeys.v25161, maskMove428), (EN.Certificate.SharedKeys.v25369,
       maskMove1060)]⟩,
     ⟨(blockIndex 68), (blockIndex 160), mark68, mark160, template420, [
       (EN.Certificate.SharedKeys.v25202, maskMove431), (EN.Certificate.SharedKeys.v25399,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 161), mark68, mark161, template420, [
       (EN.Certificate.SharedKeys.v25203, maskMove430), (EN.Certificate.SharedKeys.v25400,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 162), mark68, mark162, template420, [
       (EN.Certificate.SharedKeys.v25204, maskMove431), (EN.Certificate.SharedKeys.v25401,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 163), mark68, mark163, template420, [
       (EN.Certificate.SharedKeys.v25193, maskMove431), (EN.Certificate.SharedKeys.v25393,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 164), mark68, mark164, template420, [
       (EN.Certificate.SharedKeys.v25209, maskMove431), (EN.Certificate.SharedKeys.v25407,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 165), mark68, mark165, template420, [
       (EN.Certificate.SharedKeys.v25205, maskMove431), (EN.Certificate.SharedKeys.v25403,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 166), mark68, mark166, template420, [
       (EN.Certificate.SharedKeys.v25206, maskMove431), (EN.Certificate.SharedKeys.v25404,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 167), mark68, mark167, template420, [
       (EN.Certificate.SharedKeys.v25207, maskMove431), (EN.Certificate.SharedKeys.v25405,
       maskMove1063)]⟩,
     ⟨(blockIndex 68), (blockIndex 168), mark68, mark168, template421, [
       (EN.Certificate.SharedKeys.v24490, maskMove554), (EN.Certificate.SharedKeys.v25056,
       maskMove1239)]⟩,
     ⟨(blockIndex 68), (blockIndex 169), mark68, mark169, template421, [
       (EN.Certificate.SharedKeys.v24483, maskMove554), (EN.Certificate.SharedKeys.v25063,
       maskMove1238)]⟩,
     ⟨(blockIndex 68), (blockIndex 170), mark68, mark170, template421, [
       (EN.Certificate.SharedKeys.v24496, maskMove554), (EN.Certificate.SharedKeys.v25064,
       maskMove1239)]⟩] (by checked_rfl)

end Representatives8384

namespace Representatives8416


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 171), mark68, mark171, template421, [
      (EN.Certificate.SharedKeys.v24505, maskMove554), (EN.Certificate.SharedKeys.v25068,
      maskMove1239)]⟩,
     ⟨(blockIndex 68), (blockIndex 172), mark68, mark172, template421, [
       (EN.Certificate.SharedKeys.v24502, maskMove554), (EN.Certificate.SharedKeys.v25066,
       maskMove1239)]⟩,
     ⟨(blockIndex 68), (blockIndex 173), mark68, mark173, template421, [
       (EN.Certificate.SharedKeys.v24504, maskMove554), (EN.Certificate.SharedKeys.v25067,
       maskMove1239)]⟩,
     ⟨(blockIndex 68), (blockIndex 174), mark68, mark174, template422, [
       (EN.Certificate.SharedKeys.v24526, maskMove557), (EN.Certificate.SharedKeys.v25095,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 175), mark68, mark175, template422, [
       (EN.Certificate.SharedKeys.v24520, maskMove556), (EN.Certificate.SharedKeys.v25102,
       maskMove1241)]⟩,
     ⟨(blockIndex 68), (blockIndex 176), mark68, mark176, template422, [
       (EN.Certificate.SharedKeys.v24531, maskMove556), (EN.Certificate.SharedKeys.v25103,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 177), mark68, mark177, template422, [
       (EN.Certificate.SharedKeys.v24519, maskMove557), (EN.Certificate.SharedKeys.v25088,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 178), mark68, mark178, template422, [
       (EN.Certificate.SharedKeys.v24535, maskMove557), (EN.Certificate.SharedKeys.v25107,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 179), mark68, mark179, template422, [
       (EN.Certificate.SharedKeys.v24532, maskMove557), (EN.Certificate.SharedKeys.v25105,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 180), mark68, mark180, template422, [
       (EN.Certificate.SharedKeys.v24533, maskMove557), (EN.Certificate.SharedKeys.v25106,
       maskMove1242)]⟩,
     ⟨(blockIndex 68), (blockIndex 181), mark68, mark181, template423, [
       (EN.Certificate.SharedKeys.v24758, maskMove566), (EN.Certificate.SharedKeys.v25311,
       maskMove1249)]⟩,
     ⟨(blockIndex 68), (blockIndex 182), mark68, mark182, template423, [
       (EN.Certificate.SharedKeys.v24766, maskMove566), (EN.Certificate.SharedKeys.v25319,
       maskMove1248)]⟩,
     ⟨(blockIndex 68), (blockIndex 183), mark68, mark183, template423, [
       (EN.Certificate.SharedKeys.v24774, maskMove566), (EN.Certificate.SharedKeys.v25320,
       maskMove1249)]⟩,
     ⟨(blockIndex 68), (blockIndex 184), mark68, mark184, template423, [
       (EN.Certificate.SharedKeys.v24778, maskMove566), (EN.Certificate.SharedKeys.v25324,
       maskMove1249)]⟩,
     ⟨(blockIndex 68), (blockIndex 185), mark68, mark185, template423, [
       (EN.Certificate.SharedKeys.v24775, maskMove566), (EN.Certificate.SharedKeys.v25314,
       maskMove1251)]⟩,
     ⟨(blockIndex 68), (blockIndex 186), mark68, mark186, template423, [
       (EN.Certificate.SharedKeys.v24776, maskMove566), (EN.Certificate.SharedKeys.v25322,
       maskMove1249)]⟩,
     ⟨(blockIndex 68), (blockIndex 187), mark68, mark187, template423, [
       (EN.Certificate.SharedKeys.v24777, maskMove566), (EN.Certificate.SharedKeys.v25323,
       maskMove1249)]⟩,
     ⟨(blockIndex 68), (blockIndex 188), mark68, mark188, template424, [
       (EN.Certificate.SharedKeys.v24813, maskMove571), (EN.Certificate.SharedKeys.v25340,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 189), mark68, mark189, template424, [
       (EN.Certificate.SharedKeys.v24821, maskMove571), (EN.Certificate.SharedKeys.v25348,
       maskMove1253)]⟩,
     ⟨(blockIndex 68), (blockIndex 190), mark68, mark190, template424, [
       (EN.Certificate.SharedKeys.v24829, maskMove571), (EN.Certificate.SharedKeys.v25349,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 191), mark68, mark191, template424, [
       (EN.Certificate.SharedKeys.v24804, maskMove571), (EN.Certificate.SharedKeys.v25335,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 192), mark68, mark192, template424, [
       (EN.Certificate.SharedKeys.v24833, maskMove571), (EN.Certificate.SharedKeys.v25353,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 193), mark68, mark193, template424, [
       (EN.Certificate.SharedKeys.v24830, maskMove571), (EN.Certificate.SharedKeys.v25343,
       maskMove1256)]⟩,
     ⟨(blockIndex 68), (blockIndex 194), mark68, mark194, template424, [
       (EN.Certificate.SharedKeys.v24831, maskMove571), (EN.Certificate.SharedKeys.v25351,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 195), mark68, mark195, template424, [
       (EN.Certificate.SharedKeys.v24832, maskMove571), (EN.Certificate.SharedKeys.v25352,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 196), mark68, mark196, template425, [
       (EN.Certificate.SharedKeys.v24896, maskMove607), (EN.Certificate.SharedKeys.v25430,
       maskMove1285)]⟩,
     ⟨(blockIndex 68), (blockIndex 197), mark68, mark197, template425, [
       (EN.Certificate.SharedKeys.v24888, maskMove607), (EN.Certificate.SharedKeys.v25429,
       maskMove1284)]⟩,
     ⟨(blockIndex 68), (blockIndex 198), mark68, mark198, template425, [
       (EN.Certificate.SharedKeys.v24904, maskMove607), (EN.Certificate.SharedKeys.v25431,
       maskMove1285)]⟩,
     ⟨(blockIndex 68), (blockIndex 199), mark68, mark199, template425, [
       (EN.Certificate.SharedKeys.v24909, maskMove607), (EN.Certificate.SharedKeys.v25436,
       maskMove1285)]⟩,
     ⟨(blockIndex 68), (blockIndex 200), mark68, mark200, template425, [
       (EN.Certificate.SharedKeys.v24906, maskMove607), (EN.Certificate.SharedKeys.v25432,
       maskMove1285)]⟩,
     ⟨(blockIndex 68), (blockIndex 201), mark68, mark201, template425, [
       (EN.Certificate.SharedKeys.v24905, maskMove607), (EN.Certificate.SharedKeys.v25434,
       maskMove1285)]⟩,
     ⟨(blockIndex 68), (blockIndex 202), mark68, mark202, template425, [
       (EN.Certificate.SharedKeys.v24907, maskMove607), (EN.Certificate.SharedKeys.v25435,
       maskMove1285)]⟩] (by checked_rfl)

end Representatives8416

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8448


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 203), mark68, mark203, template426, [
      (EN.Certificate.SharedKeys.v24951, maskMove610), (EN.Certificate.SharedKeys.v25459,
      maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 204), mark68, mark204, template426, [
       (EN.Certificate.SharedKeys.v24943, maskMove610), (EN.Certificate.SharedKeys.v25458,
       maskMove1288)]⟩,
     ⟨(blockIndex 68), (blockIndex 205), mark68, mark205, template426, [
       (EN.Certificate.SharedKeys.v24959, maskMove610), (EN.Certificate.SharedKeys.v25460,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 206), mark68, mark206, template426, [
       (EN.Certificate.SharedKeys.v24934, maskMove610), (EN.Certificate.SharedKeys.v25452,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 207), mark68, mark207, template426, [
       (EN.Certificate.SharedKeys.v24964, maskMove610), (EN.Certificate.SharedKeys.v25465,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 208), mark68, mark208, template426, [
       (EN.Certificate.SharedKeys.v24961, maskMove610), (EN.Certificate.SharedKeys.v25461,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 209), mark68, mark209, template426, [
       (EN.Certificate.SharedKeys.v24960, maskMove610), (EN.Certificate.SharedKeys.v25463,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 210), mark68, mark210, template426, [
       (EN.Certificate.SharedKeys.v24962, maskMove610), (EN.Certificate.SharedKeys.v25464,
       maskMove1289)]⟩,
     ⟨(blockIndex 68), (blockIndex 211), mark68, mark211, template427, [
       (EN.Certificate.SharedKeys.v25373, maskMove617), (EN.Certificate.SharedKeys.v25513,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 212), mark68, mark212, template427, [
       (EN.Certificate.SharedKeys.v25364, maskMove617), (EN.Certificate.SharedKeys.v25518,
       maskMove1298)]⟩,
     ⟨(blockIndex 68), (blockIndex 213), mark68, mark213, template427, [
       (EN.Certificate.SharedKeys.v25381, maskMove617), (EN.Certificate.SharedKeys.v25519,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 214), mark68, mark214, template427, [
       (EN.Certificate.SharedKeys.v25385, maskMove617), (EN.Certificate.SharedKeys.v25520,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 215), mark68, mark215, template427, [
       (EN.Certificate.SharedKeys.v25368, maskMove618), (EN.Certificate.SharedKeys.v25485,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 216), mark68, mark216, template427, [
       (EN.Certificate.SharedKeys.v25382, maskMove617), (EN.Certificate.SharedKeys.v25502,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 217), mark68, mark217, template427, [
       (EN.Certificate.SharedKeys.v25376, maskMove618), (EN.Certificate.SharedKeys.v25495,
       maskMove1298)]⟩,
     ⟨(blockIndex 68), (blockIndex 218), mark68, mark218, template427, [
       (EN.Certificate.SharedKeys.v25383, maskMove617), (EN.Certificate.SharedKeys.v25508,
       maskMove1299)]⟩,
     ⟨(blockIndex 68), (blockIndex 219), mark68, mark219, template428, [
       (EN.Certificate.SharedKeys.v25409, maskMove620), (EN.Certificate.SharedKeys.v25571,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 220), mark68, mark220, template428, [
       (EN.Certificate.SharedKeys.v25400, maskMove620), (EN.Certificate.SharedKeys.v25576,
       maskMove1302)]⟩,
     ⟨(blockIndex 68), (blockIndex 221), mark68, mark221, template428, [
       (EN.Certificate.SharedKeys.v25417, maskMove620), (EN.Certificate.SharedKeys.v25577,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 222), mark68, mark222, template428, [
       (EN.Certificate.SharedKeys.v25395, maskMove620), (EN.Certificate.SharedKeys.v25534,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 223), mark68, mark223, template428, [
       (EN.Certificate.SharedKeys.v25421, maskMove620), (EN.Certificate.SharedKeys.v25578,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 224), mark68, mark224, template428, [
       (EN.Certificate.SharedKeys.v25404, maskMove621), (EN.Certificate.SharedKeys.v25543,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 225), mark68, mark225, template428, [
       (EN.Certificate.SharedKeys.v25418, maskMove620), (EN.Certificate.SharedKeys.v25560,
       maskMove1303)]⟩,
     ⟨(blockIndex 68), (blockIndex 226), mark68, mark226, template428, [
       (EN.Certificate.SharedKeys.v25412, maskMove621), (EN.Certificate.SharedKeys.v25553,
       maskMove1302)]⟩,
     ⟨(blockIndex 68), (blockIndex 227), mark68, mark227, template428, [
       (EN.Certificate.SharedKeys.v25419, maskMove620), (EN.Certificate.SharedKeys.v25566,
       maskMove1303)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template407, [
       (EN.Certificate.SharedKeys.v16814, maskMove261), (EN.Certificate.SharedKeys.v21681,
       maskMove910)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), mark69, mark70, template407, [
       (EN.Certificate.SharedKeys.v16813, maskMove262), (EN.Certificate.SharedKeys.v21682,
       maskMove911)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), mark69, mark71, template408, [
       (EN.Certificate.SharedKeys.v18024, maskMove265), (EN.Certificate.SharedKeys.v21931,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), mark69, mark72, template408, [
       (EN.Certificate.SharedKeys.v18031, maskMove265), (EN.Certificate.SharedKeys.v21938,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), mark69, mark73, template408, [
       (EN.Certificate.SharedKeys.v18042, maskMove265), (EN.Certificate.SharedKeys.v21944,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), mark69, mark74, template408, [
       (EN.Certificate.SharedKeys.v18049, maskMove265), (EN.Certificate.SharedKeys.v21951,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), mark69, mark75, template408, [
       (EN.Certificate.SharedKeys.v18046, maskMove265), (EN.Certificate.SharedKeys.v21948,
       maskMove917)]⟩] (by checked_rfl)

end Representatives8448

namespace Representatives8480


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 76), mark69, mark76, template408, [
      (EN.Certificate.SharedKeys.v18050, maskMove265), (EN.Certificate.SharedKeys.v21952,
      maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), mark69, mark77, template409, [
       (EN.Certificate.SharedKeys.v18161, maskMove268), (EN.Certificate.SharedKeys.v21994,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 78), mark69, mark78, template409, [
       (EN.Certificate.SharedKeys.v18169, maskMove268), (EN.Certificate.SharedKeys.v22008,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 79), mark69, mark79, template409, [
       (EN.Certificate.SharedKeys.v18187, maskMove268), (EN.Certificate.SharedKeys.v22014,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 80), mark69, mark80, template409, [
       (EN.Certificate.SharedKeys.v18176, maskMove268), (EN.Certificate.SharedKeys.v22001,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 81), mark69, mark81, template409, [
       (EN.Certificate.SharedKeys.v18194, maskMove268), (EN.Certificate.SharedKeys.v22021,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 82), mark69, mark82, template409, [
       (EN.Certificate.SharedKeys.v18191, maskMove268), (EN.Certificate.SharedKeys.v22018,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 83), mark69, mark83, template409, [
       (EN.Certificate.SharedKeys.v18195, maskMove268), (EN.Certificate.SharedKeys.v22022,
       maskMove920)]⟩,
     ⟨(blockIndex 69), (blockIndex 84), mark69, mark84, template410, [
       (EN.Certificate.SharedKeys.v18230, maskMove276), (EN.Certificate.SharedKeys.v22338,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 85), mark69, mark85, template410, [
       (EN.Certificate.SharedKeys.v18223, maskMove276), (EN.Certificate.SharedKeys.v22331,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 86), mark69, mark86, template410, [
       (EN.Certificate.SharedKeys.v18241, maskMove276), (EN.Certificate.SharedKeys.v22343,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 87), mark69, mark87, template410, [
       (EN.Certificate.SharedKeys.v18251, maskMove276), (EN.Certificate.SharedKeys.v22350,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 88), mark69, mark88, template410, [
       (EN.Certificate.SharedKeys.v18250, maskMove276), (EN.Certificate.SharedKeys.v22347,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 89), mark69, mark89, template410, [
       (EN.Certificate.SharedKeys.v18245, maskMove276), (EN.Certificate.SharedKeys.v22351,
       maskMove929)]⟩,
     ⟨(blockIndex 69), (blockIndex 90), mark69, mark90, template411, [
       (EN.Certificate.SharedKeys.v18321, maskMove278), (EN.Certificate.SharedKeys.v22416,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 91), mark69, mark91, template411, [
       (EN.Certificate.SharedKeys.v18306, maskMove278), (EN.Certificate.SharedKeys.v22409,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 92), mark69, mark92, template411, [
       (EN.Certificate.SharedKeys.v18332, maskMove278), (EN.Certificate.SharedKeys.v22421,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 93), mark69, mark93, template411, [
       (EN.Certificate.SharedKeys.v18314, maskMove278), (EN.Certificate.SharedKeys.v22401,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 94), mark69, mark94, template411, [
       (EN.Certificate.SharedKeys.v18342, maskMove278), (EN.Certificate.SharedKeys.v22428,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 95), mark69, mark95, template411, [
       (EN.Certificate.SharedKeys.v18341, maskMove278), (EN.Certificate.SharedKeys.v22425,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 96), mark69, mark96, template411, [
       (EN.Certificate.SharedKeys.v18336, maskMove278), (EN.Certificate.SharedKeys.v22429,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 97), mark69, mark97, template412, [
       (EN.Certificate.SharedKeys.v22197, maskMove289), (EN.Certificate.SharedKeys.v24331,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 98), mark69, mark98, template412, [
       (EN.Certificate.SharedKeys.v22189, maskMove289), (EN.Certificate.SharedKeys.v24340,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 99), mark69, mark99, template412, [
       (EN.Certificate.SharedKeys.v22210, maskMove289), (EN.Certificate.SharedKeys.v24346,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 100), mark69, mark100, template412, [
       (EN.Certificate.SharedKeys.v22225, maskMove289), (EN.Certificate.SharedKeys.v24361,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 101), mark69, mark101, template412, [
       (EN.Certificate.SharedKeys.v22222, maskMove289), (EN.Certificate.SharedKeys.v24351,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 102), mark69, mark102, template412, [
       (EN.Certificate.SharedKeys.v22224, maskMove289), (EN.Certificate.SharedKeys.v24359,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 103), mark69, mark103, template412, [
       (EN.Certificate.SharedKeys.v22215, maskMove289), (EN.Certificate.SharedKeys.v24356,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 104), mark69, mark104, template413, [
       (EN.Certificate.SharedKeys.v22297, maskMove291), (EN.Certificate.SharedKeys.v24379,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 105), mark69, mark105, template413, [
       (EN.Certificate.SharedKeys.v22280, maskMove291), (EN.Certificate.SharedKeys.v24388,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 106), mark69, mark106, template413, [
       (EN.Certificate.SharedKeys.v22310, maskMove291), (EN.Certificate.SharedKeys.v24394,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), mark69, mark107, template413, [
       (EN.Certificate.SharedKeys.v22289, maskMove291), (EN.Certificate.SharedKeys.v24371,
       maskMove944)]⟩] (by checked_rfl)

end Representatives8480

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8512


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 108), mark69, mark108, template413, [
      (EN.Certificate.SharedKeys.v22325, maskMove291), (EN.Certificate.SharedKeys.v24409,
      maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), mark69, mark109, template413, [
       (EN.Certificate.SharedKeys.v22322, maskMove291), (EN.Certificate.SharedKeys.v24399,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), mark69, mark110, template413, [
       (EN.Certificate.SharedKeys.v22324, maskMove291), (EN.Certificate.SharedKeys.v24407,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), mark69, mark111, template413, [
       (EN.Certificate.SharedKeys.v22315, maskMove291), (EN.Certificate.SharedKeys.v24404,
       maskMove944)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), mark69, mark125, template414, [
       (EN.Certificate.SharedKeys.v24136, maskMove397), (EN.Certificate.SharedKeys.v24542,
       maskMove1031)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template414, [
       (EN.Certificate.SharedKeys.v24138, maskMove397), (EN.Certificate.SharedKeys.v24541,
       maskMove1030)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), mark69, mark127, template415, [
       (EN.Certificate.SharedKeys.v22081, maskMove402), (EN.Certificate.SharedKeys.v24763,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template415, [
       (EN.Certificate.SharedKeys.v22095, maskMove402), (EN.Certificate.SharedKeys.v24778,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), mark69, mark129, template415, [
       (EN.Certificate.SharedKeys.v22093, maskMove402), (EN.Certificate.SharedKeys.v24784,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), mark69, mark130, template415, [
       (EN.Certificate.SharedKeys.v22092, maskMove402), (EN.Certificate.SharedKeys.v24798,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), mark69, mark131, template415, [
       (EN.Certificate.SharedKeys.v22087, maskMove402), (EN.Certificate.SharedKeys.v24789,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template415, [
       (EN.Certificate.SharedKeys.v22094, maskMove402), (EN.Certificate.SharedKeys.v24796,
       maskMove1034)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template416, [
       (EN.Certificate.SharedKeys.v24177, maskMove405), (EN.Certificate.SharedKeys.v24818,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template416, [
       (EN.Certificate.SharedKeys.v24192, maskMove405), (EN.Certificate.SharedKeys.v24833,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template416, [
       (EN.Certificate.SharedKeys.v24193, maskMove405), (EN.Certificate.SharedKeys.v24839,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template416, [
       (EN.Certificate.SharedKeys.v24191, maskMove405), (EN.Certificate.SharedKeys.v24809,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template416, [
       (EN.Certificate.SharedKeys.v24190, maskMove405), (EN.Certificate.SharedKeys.v24853,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template416, [
       (EN.Certificate.SharedKeys.v24184, maskMove405), (EN.Certificate.SharedKeys.v24844,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template416, [
       (EN.Certificate.SharedKeys.v24194, maskMove405), (EN.Certificate.SharedKeys.v24851,
       maskMove1037)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template417, [
       (EN.Certificate.SharedKeys.v24553, maskMove414), (EN.Certificate.SharedKeys.v24902,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template417, [
       (EN.Certificate.SharedKeys.v24547, maskMove416), (EN.Certificate.SharedKeys.v24909,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template417, [
       (EN.Certificate.SharedKeys.v24552, maskMove416), (EN.Certificate.SharedKeys.v24915,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template417, [
       (EN.Certificate.SharedKeys.v24558, maskMove416), (EN.Certificate.SharedKeys.v24930,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template417, [
       (EN.Certificate.SharedKeys.v24556, maskMove416), (EN.Certificate.SharedKeys.v24924,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template417, [
       (EN.Certificate.SharedKeys.v24559, maskMove416), (EN.Certificate.SharedKeys.v24927,
       maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template418, [
       (EN.Certificate.SharedKeys.v24582, maskMove419), (EN.Certificate.SharedKeys.v24957,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template418, [
       (EN.Certificate.SharedKeys.v24576, maskMove419), (EN.Certificate.SharedKeys.v24964,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template418, [
       (EN.Certificate.SharedKeys.v24587, maskMove419), (EN.Certificate.SharedKeys.v24970,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template418, [
       (EN.Certificate.SharedKeys.v24568, maskMove419), (EN.Certificate.SharedKeys.v24940,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template418, [
       (EN.Certificate.SharedKeys.v24596, maskMove419), (EN.Certificate.SharedKeys.v24985,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template418, [
       (EN.Certificate.SharedKeys.v24591, maskMove419), (EN.Certificate.SharedKeys.v24979,
       maskMove1052)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), mark69, mark152, template418, [
       (EN.Certificate.SharedKeys.v24594, maskMove419), (EN.Certificate.SharedKeys.v24982,
       maskMove1052)]⟩] (by checked_rfl)

end Representatives8512

namespace Representatives8544


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 153), mark69, mark153, template419, [
      (EN.Certificate.SharedKeys.v25170, maskMove427), (EN.Certificate.SharedKeys.v25379,
      maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), mark69, mark154, template419, [
       (EN.Certificate.SharedKeys.v25163, maskMove427), (EN.Certificate.SharedKeys.v25385,
       maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), mark69, mark155, template419, [
       (EN.Certificate.SharedKeys.v25176, maskMove427), (EN.Certificate.SharedKeys.v25389,
       maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), mark69, mark156, template419, [
       (EN.Certificate.SharedKeys.v25191, maskMove427), (EN.Certificate.SharedKeys.v25390,
       maskMove1061)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), mark69, mark157, template419, [
       (EN.Certificate.SharedKeys.v25181, maskMove427), (EN.Certificate.SharedKeys.v25370,
       maskMove1061)]⟩,
     ⟨(blockIndex 69), (blockIndex 158), mark69, mark158, template419, [
       (EN.Certificate.SharedKeys.v25185, maskMove427), (EN.Certificate.SharedKeys.v25384,
       maskMove1061)]⟩,
     ⟨(blockIndex 69), (blockIndex 159), mark69, mark159, template419, [
       (EN.Certificate.SharedKeys.v25188, maskMove427), (EN.Certificate.SharedKeys.v25388,
       maskMove1061)]⟩,
     ⟨(blockIndex 69), (blockIndex 160), mark69, mark160, template420, [
       (EN.Certificate.SharedKeys.v25216, maskMove430), (EN.Certificate.SharedKeys.v25415,
       maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 161), mark69, mark161, template420, [
       (EN.Certificate.SharedKeys.v25209, maskMove430), (EN.Certificate.SharedKeys.v25421,
       maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 162), mark69, mark162, template420, [
       (EN.Certificate.SharedKeys.v25222, maskMove430), (EN.Certificate.SharedKeys.v25425,
       maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 163), mark69, mark163, template420, [
       (EN.Certificate.SharedKeys.v25200, maskMove430), (EN.Certificate.SharedKeys.v25397,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 164), mark69, mark164, template420, [
       (EN.Certificate.SharedKeys.v25237, maskMove430), (EN.Certificate.SharedKeys.v25426,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 165), mark69, mark165, template420, [
       (EN.Certificate.SharedKeys.v25227, maskMove430), (EN.Certificate.SharedKeys.v25406,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 166), mark69, mark166, template420, [
       (EN.Certificate.SharedKeys.v25231, maskMove430), (EN.Certificate.SharedKeys.v25420,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 167), mark69, mark167, template420, [
       (EN.Certificate.SharedKeys.v25234, maskMove430), (EN.Certificate.SharedKeys.v25424,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 168), mark69, mark168, template421, [
       (EN.Certificate.SharedKeys.v24494, maskMove554), (EN.Certificate.SharedKeys.v25060,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 169), mark69, mark169, template421, [
       (EN.Certificate.SharedKeys.v24487, maskMove554), (EN.Certificate.SharedKeys.v25068,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 170), mark69, mark170, template421, [
       (EN.Certificate.SharedKeys.v24500, maskMove554), (EN.Certificate.SharedKeys.v25073,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 171), mark69, mark171, template421, [
       (EN.Certificate.SharedKeys.v24515, maskMove554), (EN.Certificate.SharedKeys.v25083,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 172), mark69, mark172, template421, [
       (EN.Certificate.SharedKeys.v24509, maskMove554), (EN.Certificate.SharedKeys.v25078,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 173), mark69, mark173, template421, [
       (EN.Certificate.SharedKeys.v24514, maskMove554), (EN.Certificate.SharedKeys.v25081,
       maskMove1238)]⟩,
     ⟨(blockIndex 69), (blockIndex 174), mark69, mark174, template422, [
       (EN.Certificate.SharedKeys.v24529, maskMove556), (EN.Certificate.SharedKeys.v25099,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 175), mark69, mark175, template422, [
       (EN.Certificate.SharedKeys.v24524, maskMove556), (EN.Certificate.SharedKeys.v25107,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 176), mark69, mark176, template422, [
       (EN.Certificate.SharedKeys.v24535, maskMove556), (EN.Certificate.SharedKeys.v25112,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 177), mark69, mark177, template422, [
       (EN.Certificate.SharedKeys.v24524, maskMove557), (EN.Certificate.SharedKeys.v25092,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 178), mark69, mark178, template422, [
       (EN.Certificate.SharedKeys.v24542, maskMove556), (EN.Certificate.SharedKeys.v25122,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 179), mark69, mark179, template422, [
       (EN.Certificate.SharedKeys.v24538, maskMove556), (EN.Certificate.SharedKeys.v25117,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 180), mark69, mark180, template422, [
       (EN.Certificate.SharedKeys.v24541, maskMove557), (EN.Certificate.SharedKeys.v25120,
       maskMove1241)]⟩,
     ⟨(blockIndex 69), (blockIndex 181), mark69, mark181, template423, [
       (EN.Certificate.SharedKeys.v24763, maskMove566), (EN.Certificate.SharedKeys.v25316,
       maskMove1248)]⟩,
     ⟨(blockIndex 69), (blockIndex 182), mark69, mark182, template423, [
       (EN.Certificate.SharedKeys.v24771, maskMove566), (EN.Certificate.SharedKeys.v25324,
       maskMove1248)]⟩,
     ⟨(blockIndex 69), (blockIndex 183), mark69, mark183, template423, [
       (EN.Certificate.SharedKeys.v24784, maskMove566), (EN.Certificate.SharedKeys.v25328,
       maskMove1248)]⟩,
     ⟨(blockIndex 69), (blockIndex 184), mark69, mark184, template423, [
       (EN.Certificate.SharedKeys.v24798, maskMove566), (EN.Certificate.SharedKeys.v25330,
       maskMove1248)]⟩] (by checked_rfl)

end Representatives8544

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8576


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 185), mark69, mark185, template423, [
      (EN.Certificate.SharedKeys.v24789, maskMove566), (EN.Certificate.SharedKeys.v25316,
      maskMove1250)]⟩,
     ⟨(blockIndex 69), (blockIndex 186), mark69, mark186, template423, [
       (EN.Certificate.SharedKeys.v24793, maskMove566), (EN.Certificate.SharedKeys.v25324,
       maskMove1250)]⟩,
     ⟨(blockIndex 69), (blockIndex 187), mark69, mark187, template423, [
       (EN.Certificate.SharedKeys.v24796, maskMove566), (EN.Certificate.SharedKeys.v25328,
       maskMove1250)]⟩,
     ⟨(blockIndex 69), (blockIndex 188), mark69, mark188, template424, [
       (EN.Certificate.SharedKeys.v24818, maskMove571), (EN.Certificate.SharedKeys.v25345,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 189), mark69, mark189, template424, [
       (EN.Certificate.SharedKeys.v24826, maskMove571), (EN.Certificate.SharedKeys.v25353,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 190), mark69, mark190, template424, [
       (EN.Certificate.SharedKeys.v24839, maskMove571), (EN.Certificate.SharedKeys.v25357,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 191), mark69, mark191, template424, [
       (EN.Certificate.SharedKeys.v24809, maskMove571), (EN.Certificate.SharedKeys.v25337,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 192), mark69, mark192, template424, [
       (EN.Certificate.SharedKeys.v24853, maskMove571), (EN.Certificate.SharedKeys.v25359,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 193), mark69, mark193, template424, [
       (EN.Certificate.SharedKeys.v24844, maskMove571), (EN.Certificate.SharedKeys.v25345,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 194), mark69, mark194, template424, [
       (EN.Certificate.SharedKeys.v24848, maskMove571), (EN.Certificate.SharedKeys.v25353,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 195), mark69, mark195, template424, [
       (EN.Certificate.SharedKeys.v24851, maskMove571), (EN.Certificate.SharedKeys.v25357,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 196), mark69, mark196, template425, [
       (EN.Certificate.SharedKeys.v24902, maskMove607), (EN.Certificate.SharedKeys.v25442,
       maskMove1284)]⟩,
     ⟨(blockIndex 69), (blockIndex 197), mark69, mark197, template425, [
       (EN.Certificate.SharedKeys.v24894, maskMove607), (EN.Certificate.SharedKeys.v25436,
       maskMove1284)]⟩,
     ⟨(blockIndex 69), (blockIndex 198), mark69, mark198, template425, [
       (EN.Certificate.SharedKeys.v24915, maskMove607), (EN.Certificate.SharedKeys.v25446,
       maskMove1284)]⟩,
     ⟨(blockIndex 69), (blockIndex 199), mark69, mark199, template425, [
       (EN.Certificate.SharedKeys.v24930, maskMove607), (EN.Certificate.SharedKeys.v25448,
       maskMove1284)]⟩,
     ⟨(blockIndex 69), (blockIndex 200), mark69, mark200, template425, [
       (EN.Certificate.SharedKeys.v24924, maskMove607), (EN.Certificate.SharedKeys.v25442,
       maskMove1286)]⟩,
     ⟨(blockIndex 69), (blockIndex 201), mark69, mark201, template425, [
       (EN.Certificate.SharedKeys.v24920, maskMove607), (EN.Certificate.SharedKeys.v25436,
       maskMove1286)]⟩,
     ⟨(blockIndex 69), (blockIndex 202), mark69, mark202, template425, [
       (EN.Certificate.SharedKeys.v24927, maskMove607), (EN.Certificate.SharedKeys.v25446,
       maskMove1286)]⟩,
     ⟨(blockIndex 69), (blockIndex 203), mark69, mark203, template426, [
       (EN.Certificate.SharedKeys.v24957, maskMove610), (EN.Certificate.SharedKeys.v25471,
       maskMove1288)]⟩,
     ⟨(blockIndex 69), (blockIndex 204), mark69, mark204, template426, [
       (EN.Certificate.SharedKeys.v24949, maskMove610), (EN.Certificate.SharedKeys.v25465,
       maskMove1288)]⟩,
     ⟨(blockIndex 69), (blockIndex 205), mark69, mark205, template426, [
       (EN.Certificate.SharedKeys.v24970, maskMove610), (EN.Certificate.SharedKeys.v25475,
       maskMove1288)]⟩,
     ⟨(blockIndex 69), (blockIndex 206), mark69, mark206, template426, [
       (EN.Certificate.SharedKeys.v24940, maskMove610), (EN.Certificate.SharedKeys.v25455,
       maskMove1288)]⟩,
     ⟨(blockIndex 69), (blockIndex 207), mark69, mark207, template426, [
       (EN.Certificate.SharedKeys.v24985, maskMove610), (EN.Certificate.SharedKeys.v25477,
       maskMove1288)]⟩,
     ⟨(blockIndex 69), (blockIndex 208), mark69, mark208, template426, [
       (EN.Certificate.SharedKeys.v24979, maskMove610), (EN.Certificate.SharedKeys.v25471,
       maskMove1290)]⟩,
     ⟨(blockIndex 69), (blockIndex 209), mark69, mark209, template426, [
       (EN.Certificate.SharedKeys.v24975, maskMove610), (EN.Certificate.SharedKeys.v25465,
       maskMove1290)]⟩,
     ⟨(blockIndex 69), (blockIndex 210), mark69, mark210, template426, [
       (EN.Certificate.SharedKeys.v24982, maskMove610), (EN.Certificate.SharedKeys.v25475,
       maskMove1290)]⟩,
     ⟨(blockIndex 69), (blockIndex 211), mark69, mark211, template427, [
       (EN.Certificate.SharedKeys.v25379, maskMove617), (EN.Certificate.SharedKeys.v25515,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 212), mark69, mark212, template427, [
       (EN.Certificate.SharedKeys.v25371, maskMove617), (EN.Certificate.SharedKeys.v25520,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 213), mark69, mark213, template427, [
       (EN.Certificate.SharedKeys.v25389, maskMove617), (EN.Certificate.SharedKeys.v25523,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 214), mark69, mark214, template427, [
       (EN.Certificate.SharedKeys.v25390, maskMove618), (EN.Certificate.SharedKeys.v25525,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 215), mark69, mark215, template427, [
       (EN.Certificate.SharedKeys.v25370, maskMove618), (EN.Certificate.SharedKeys.v25487,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 216), mark69, mark216, template427, [
       (EN.Certificate.SharedKeys.v25384, maskMove618), (EN.Certificate.SharedKeys.v25504,
       maskMove1298)]⟩] (by checked_rfl)

end Representatives8576

namespace Representatives8608


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 217), mark69, mark217, template427, [
      (EN.Certificate.SharedKeys.v25378, maskMove618), (EN.Certificate.SharedKeys.v25497,
      maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 218), mark69, mark218, template427, [
       (EN.Certificate.SharedKeys.v25388, maskMove618), (EN.Certificate.SharedKeys.v25510,
       maskMove1298)]⟩,
     ⟨(blockIndex 69), (blockIndex 219), mark69, mark219, template428, [
       (EN.Certificate.SharedKeys.v25415, maskMove620), (EN.Certificate.SharedKeys.v25573,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 220), mark69, mark220, template428, [
       (EN.Certificate.SharedKeys.v25407, maskMove620), (EN.Certificate.SharedKeys.v25578,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 221), mark69, mark221, template428, [
       (EN.Certificate.SharedKeys.v25425, maskMove620), (EN.Certificate.SharedKeys.v25581,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 222), mark69, mark222, template428, [
       (EN.Certificate.SharedKeys.v25397, maskMove621), (EN.Certificate.SharedKeys.v25536,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 223), mark69, mark223, template428, [
       (EN.Certificate.SharedKeys.v25426, maskMove621), (EN.Certificate.SharedKeys.v25583,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 224), mark69, mark224, template428, [
       (EN.Certificate.SharedKeys.v25406, maskMove621), (EN.Certificate.SharedKeys.v25545,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 225), mark69, mark225, template428, [
       (EN.Certificate.SharedKeys.v25420, maskMove621), (EN.Certificate.SharedKeys.v25562,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 226), mark69, mark226, template428, [
       (EN.Certificate.SharedKeys.v25414, maskMove621), (EN.Certificate.SharedKeys.v25555,
       maskMove1302)]⟩,
     ⟨(blockIndex 69), (blockIndex 227), mark69, mark227, template428, [
       (EN.Certificate.SharedKeys.v25424, maskMove621), (EN.Certificate.SharedKeys.v25568,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), mark70, mark70, template407, [
       (EN.Certificate.SharedKeys.v16812, maskMove261), (EN.Certificate.SharedKeys.v21684,
       maskMove910)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), mark70, mark71, template408, [
       (EN.Certificate.SharedKeys.v18026, maskMove265), (EN.Certificate.SharedKeys.v21933,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), mark70, mark72, template408, [
       (EN.Certificate.SharedKeys.v18033, maskMove265), (EN.Certificate.SharedKeys.v21941,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), mark70, mark73, template408, [
       (EN.Certificate.SharedKeys.v18044, maskMove265), (EN.Certificate.SharedKeys.v21946,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), mark70, mark74, template408, [
       (EN.Certificate.SharedKeys.v18051, maskMove265), (EN.Certificate.SharedKeys.v21953,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), mark70, mark75, template408, [
       (EN.Certificate.SharedKeys.v18048, maskMove265), (EN.Certificate.SharedKeys.v21950,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), mark70, mark76, template408, [
       (EN.Certificate.SharedKeys.v18053, maskMove265), (EN.Certificate.SharedKeys.v21956,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), mark70, mark77, template409, [
       (EN.Certificate.SharedKeys.v18163, maskMove268), (EN.Certificate.SharedKeys.v21996,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 78), mark70, mark78, template409, [
       (EN.Certificate.SharedKeys.v18171, maskMove268), (EN.Certificate.SharedKeys.v22011,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 79), mark70, mark79, template409, [
       (EN.Certificate.SharedKeys.v18189, maskMove268), (EN.Certificate.SharedKeys.v22016,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 80), mark70, mark80, template409, [
       (EN.Certificate.SharedKeys.v18178, maskMove268), (EN.Certificate.SharedKeys.v22003,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 81), mark70, mark81, template409, [
       (EN.Certificate.SharedKeys.v18196, maskMove268), (EN.Certificate.SharedKeys.v22023,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 82), mark70, mark82, template409, [
       (EN.Certificate.SharedKeys.v18193, maskMove268), (EN.Certificate.SharedKeys.v22020,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 83), mark70, mark83, template409, [
       (EN.Certificate.SharedKeys.v18198, maskMove268), (EN.Certificate.SharedKeys.v22026,
       maskMove920)]⟩,
     ⟨(blockIndex 70), (blockIndex 84), mark70, mark84, template410, [
       (EN.Certificate.SharedKeys.v18228, maskMove276), (EN.Certificate.SharedKeys.v22340,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 85), mark70, mark85, template410, [
       (EN.Certificate.SharedKeys.v18221, maskMove276), (EN.Certificate.SharedKeys.v22334,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 86), mark70, mark86, template410, [
       (EN.Certificate.SharedKeys.v18239, maskMove276), (EN.Certificate.SharedKeys.v22345,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 87), mark70, mark87, template410, [
       (EN.Certificate.SharedKeys.v18248, maskMove276), (EN.Certificate.SharedKeys.v22352,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 88), mark70, mark88, template410, [
       (EN.Certificate.SharedKeys.v18247, maskMove276), (EN.Certificate.SharedKeys.v22349,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 89), mark70, mark89, template410, [
       (EN.Certificate.SharedKeys.v18243, maskMove276), (EN.Certificate.SharedKeys.v22355,
       maskMove929)]⟩,
     ⟨(blockIndex 70), (blockIndex 90), mark70, mark90, template411, [
       (EN.Certificate.SharedKeys.v18319, maskMove278), (EN.Certificate.SharedKeys.v22418,
       maskMove932)]⟩] (by checked_rfl)

end Representatives8608

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8640


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 91), mark70, mark91, template411, [
      (EN.Certificate.SharedKeys.v18304, maskMove278), (EN.Certificate.SharedKeys.v22412,
      maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 92), mark70, mark92, template411, [
       (EN.Certificate.SharedKeys.v18330, maskMove278), (EN.Certificate.SharedKeys.v22423,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 93), mark70, mark93, template411, [
       (EN.Certificate.SharedKeys.v18312, maskMove278), (EN.Certificate.SharedKeys.v22403,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 94), mark70, mark94, template411, [
       (EN.Certificate.SharedKeys.v18339, maskMove278), (EN.Certificate.SharedKeys.v22430,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 95), mark70, mark95, template411, [
       (EN.Certificate.SharedKeys.v18338, maskMove278), (EN.Certificate.SharedKeys.v22427,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 96), mark70, mark96, template411, [
       (EN.Certificate.SharedKeys.v18334, maskMove278), (EN.Certificate.SharedKeys.v22433,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 97), mark70, mark97, template412, [
       (EN.Certificate.SharedKeys.v22194, maskMove289), (EN.Certificate.SharedKeys.v24332,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 98), mark70, mark98, template412, [
       (EN.Certificate.SharedKeys.v22186, maskMove289), (EN.Certificate.SharedKeys.v24341,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 99), mark70, mark99, template412, [
       (EN.Certificate.SharedKeys.v22207, maskMove289), (EN.Certificate.SharedKeys.v24347,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 100), mark70, mark100, template412, [
       (EN.Certificate.SharedKeys.v22219, maskMove289), (EN.Certificate.SharedKeys.v24362,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 101), mark70, mark101, template412, [
       (EN.Certificate.SharedKeys.v22217, maskMove289), (EN.Certificate.SharedKeys.v24352,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 102), mark70, mark102, template412, [
       (EN.Certificate.SharedKeys.v22218, maskMove289), (EN.Certificate.SharedKeys.v24360,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 103), mark70, mark103, template412, [
       (EN.Certificate.SharedKeys.v22212, maskMove289), (EN.Certificate.SharedKeys.v24357,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 104), mark70, mark104, template413, [
       (EN.Certificate.SharedKeys.v22294, maskMove291), (EN.Certificate.SharedKeys.v24380,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 105), mark70, mark105, template413, [
       (EN.Certificate.SharedKeys.v22277, maskMove291), (EN.Certificate.SharedKeys.v24389,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 106), mark70, mark106, template413, [
       (EN.Certificate.SharedKeys.v22307, maskMove291), (EN.Certificate.SharedKeys.v24395,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 107), mark70, mark107, template413, [
       (EN.Certificate.SharedKeys.v22286, maskMove291), (EN.Certificate.SharedKeys.v24372,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 108), mark70, mark108, template413, [
       (EN.Certificate.SharedKeys.v22319, maskMove291), (EN.Certificate.SharedKeys.v24410,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), mark70, mark109, template413, [
       (EN.Certificate.SharedKeys.v22317, maskMove291), (EN.Certificate.SharedKeys.v24400,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), mark70, mark110, template413, [
       (EN.Certificate.SharedKeys.v22318, maskMove291), (EN.Certificate.SharedKeys.v24408,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), mark70, mark111, template413, [
       (EN.Certificate.SharedKeys.v22312, maskMove291), (EN.Certificate.SharedKeys.v24405,
       maskMove944)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), mark70, mark126, template414, [
       (EN.Certificate.SharedKeys.v24145, maskMove397), (EN.Certificate.SharedKeys.v24540,
       maskMove1031)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), mark70, mark127, template415, [
       (EN.Certificate.SharedKeys.v22085, maskMove402), (EN.Certificate.SharedKeys.v24764,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), mark70, mark128, template415, [
       (EN.Certificate.SharedKeys.v22106, maskMove402), (EN.Certificate.SharedKeys.v24779,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), mark70, mark129, template415, [
       (EN.Certificate.SharedKeys.v22100, maskMove402), (EN.Certificate.SharedKeys.v24785,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), mark70, mark130, template415, [
       (EN.Certificate.SharedKeys.v22096, maskMove402), (EN.Certificate.SharedKeys.v24799,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), mark70, mark131, template415, [
       (EN.Certificate.SharedKeys.v22091, maskMove402), (EN.Certificate.SharedKeys.v24790,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), mark70, mark132, template415, [
       (EN.Certificate.SharedKeys.v22103, maskMove402), (EN.Certificate.SharedKeys.v24797,
       maskMove1034)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), mark70, mark133, template416, [
       (EN.Certificate.SharedKeys.v24182, maskMove405), (EN.Certificate.SharedKeys.v24819,
       maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), mark70, mark134, template416, [
       (EN.Certificate.SharedKeys.v24205, maskMove405), (EN.Certificate.SharedKeys.v24834,
       maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), mark70, mark135, template416, [
       (EN.Certificate.SharedKeys.v24208, maskMove405), (EN.Certificate.SharedKeys.v24840,
       maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), mark70, mark136, template416, [
       (EN.Certificate.SharedKeys.v24200, maskMove405), (EN.Certificate.SharedKeys.v24810,
       maskMove1037)]⟩] (by checked_rfl)

end Representatives8640

namespace Representatives8672


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 137), mark70, mark137, template416, [
      (EN.Certificate.SharedKeys.v24195, maskMove405), (EN.Certificate.SharedKeys.v24854,
      maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), mark70, mark138, template416, [
       (EN.Certificate.SharedKeys.v24189, maskMove405), (EN.Certificate.SharedKeys.v24845,
       maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), mark70, mark139, template416, [
       (EN.Certificate.SharedKeys.v24210, maskMove405), (EN.Certificate.SharedKeys.v24852,
       maskMove1037)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), mark70, mark140, template417, [
       (EN.Certificate.SharedKeys.v24554, maskMove414), (EN.Certificate.SharedKeys.v24901,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), mark70, mark141, template417, [
       (EN.Certificate.SharedKeys.v24548, maskMove416), (EN.Certificate.SharedKeys.v24908,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), mark70, mark142, template417, [
       (EN.Certificate.SharedKeys.v24554, maskMove416), (EN.Certificate.SharedKeys.v24914,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), mark70, mark143, template417, [
       (EN.Certificate.SharedKeys.v24560, maskMove416), (EN.Certificate.SharedKeys.v24929,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), mark70, mark144, template417, [
       (EN.Certificate.SharedKeys.v24557, maskMove416), (EN.Certificate.SharedKeys.v24923,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), mark70, mark145, template417, [
       (EN.Certificate.SharedKeys.v24560, maskMove414), (EN.Certificate.SharedKeys.v24926,
       maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), mark70, mark146, template418, [
       (EN.Certificate.SharedKeys.v24583, maskMove419), (EN.Certificate.SharedKeys.v24956,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), mark70, mark147, template418, [
       (EN.Certificate.SharedKeys.v24577, maskMove419), (EN.Certificate.SharedKeys.v24963,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 148), mark70, mark148, template418, [
       (EN.Certificate.SharedKeys.v24588, maskMove419), (EN.Certificate.SharedKeys.v24969,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), mark70, mark149, template418, [
       (EN.Certificate.SharedKeys.v24569, maskMove419), (EN.Certificate.SharedKeys.v24939,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), mark70, mark150, template418, [
       (EN.Certificate.SharedKeys.v24597, maskMove419), (EN.Certificate.SharedKeys.v24984,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), mark70, mark151, template418, [
       (EN.Certificate.SharedKeys.v24592, maskMove419), (EN.Certificate.SharedKeys.v24978,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), mark70, mark152, template418, [
       (EN.Certificate.SharedKeys.v24595, maskMove419), (EN.Certificate.SharedKeys.v24981,
       maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), mark70, mark153, template419, [
       (EN.Certificate.SharedKeys.v25169, maskMove427), (EN.Certificate.SharedKeys.v25378,
       maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), mark70, mark154, template419, [
       (EN.Certificate.SharedKeys.v25162, maskMove427), (EN.Certificate.SharedKeys.v25384,
       maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 155), mark70, mark155, template419, [
       (EN.Certificate.SharedKeys.v25175, maskMove427), (EN.Certificate.SharedKeys.v25388,
       maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), mark70, mark156, template419, [
       (EN.Certificate.SharedKeys.v25190, maskMove427), (EN.Certificate.SharedKeys.v25391,
       maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), mark70, mark157, template419, [
       (EN.Certificate.SharedKeys.v25180, maskMove427), (EN.Certificate.SharedKeys.v25371,
       maskMove1061)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), mark70, mark158, template419, [
       (EN.Certificate.SharedKeys.v25184, maskMove427), (EN.Certificate.SharedKeys.v25385,
       maskMove1061)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), mark70, mark159, template419, [
       (EN.Certificate.SharedKeys.v25187, maskMove427), (EN.Certificate.SharedKeys.v25389,
       maskMove1061)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), mark70, mark160, template420, [
       (EN.Certificate.SharedKeys.v25215, maskMove430), (EN.Certificate.SharedKeys.v25414,
       maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), mark70, mark161, template420, [
       (EN.Certificate.SharedKeys.v25208, maskMove430), (EN.Certificate.SharedKeys.v25420,
       maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), mark70, mark162, template420, [
       (EN.Certificate.SharedKeys.v25221, maskMove430), (EN.Certificate.SharedKeys.v25424,
       maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 163), mark70, mark163, template420, [
       (EN.Certificate.SharedKeys.v25199, maskMove430), (EN.Certificate.SharedKeys.v25397,
       maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), mark70, mark164, template420, [
       (EN.Certificate.SharedKeys.v25236, maskMove430), (EN.Certificate.SharedKeys.v25427,
       maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), mark70, mark165, template420, [
       (EN.Certificate.SharedKeys.v25226, maskMove430), (EN.Certificate.SharedKeys.v25407,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), mark70, mark166, template420, [
       (EN.Certificate.SharedKeys.v25230, maskMove430), (EN.Certificate.SharedKeys.v25421,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), mark70, mark167, template420, [
       (EN.Certificate.SharedKeys.v25233, maskMove430), (EN.Certificate.SharedKeys.v25425,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), mark70, mark168, template421, [
       (EN.Certificate.SharedKeys.v24492, maskMove554), (EN.Certificate.SharedKeys.v25061,
       maskMove1238)]⟩] (by checked_rfl)

end Representatives8672

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8704


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 169), mark70, mark169, template421, [
      (EN.Certificate.SharedKeys.v24485, maskMove554), (EN.Certificate.SharedKeys.v25069,
      maskMove1238)]⟩,
     ⟨(blockIndex 70), (blockIndex 170), mark70, mark170, template421, [
       (EN.Certificate.SharedKeys.v24498, maskMove554), (EN.Certificate.SharedKeys.v25074,
       maskMove1238)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), mark70, mark171, template421, [
       (EN.Certificate.SharedKeys.v24512, maskMove554), (EN.Certificate.SharedKeys.v25084,
       maskMove1238)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), mark70, mark172, template421, [
       (EN.Certificate.SharedKeys.v24507, maskMove554), (EN.Certificate.SharedKeys.v25079,
       maskMove1238)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), mark70, mark173, template421, [
       (EN.Certificate.SharedKeys.v24511, maskMove554), (EN.Certificate.SharedKeys.v25082,
       maskMove1238)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), mark70, mark174, template422, [
       (EN.Certificate.SharedKeys.v24528, maskMove556), (EN.Certificate.SharedKeys.v25100,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), mark70, mark175, template422, [
       (EN.Certificate.SharedKeys.v24522, maskMove556), (EN.Certificate.SharedKeys.v25108,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), mark70, mark176, template422, [
       (EN.Certificate.SharedKeys.v24533, maskMove556), (EN.Certificate.SharedKeys.v25113,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), mark70, mark177, template422, [
       (EN.Certificate.SharedKeys.v24523, maskMove557), (EN.Certificate.SharedKeys.v25093,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), mark70, mark178, template422, [
       (EN.Certificate.SharedKeys.v24541, maskMove556), (EN.Certificate.SharedKeys.v25123,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), mark70, mark179, template422, [
       (EN.Certificate.SharedKeys.v24537, maskMove556), (EN.Certificate.SharedKeys.v25118,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 180), mark70, mark180, template422, [
       (EN.Certificate.SharedKeys.v24540, maskMove556), (EN.Certificate.SharedKeys.v25121,
       maskMove1241)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), mark70, mark181, template423, [
       (EN.Certificate.SharedKeys.v24764, maskMove566), (EN.Certificate.SharedKeys.v25317,
       maskMove1248)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), mark70, mark182, template423, [
       (EN.Certificate.SharedKeys.v24772, maskMove566), (EN.Certificate.SharedKeys.v25325,
       maskMove1248)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), mark70, mark183, template423, [
       (EN.Certificate.SharedKeys.v24785, maskMove566), (EN.Certificate.SharedKeys.v25329,
       maskMove1248)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), mark70, mark184, template423, [
       (EN.Certificate.SharedKeys.v24799, maskMove566), (EN.Certificate.SharedKeys.v25331,
       maskMove1248)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), mark70, mark185, template423, [
       (EN.Certificate.SharedKeys.v24790, maskMove566), (EN.Certificate.SharedKeys.v25317,
       maskMove1250)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), mark70, mark186, template423, [
       (EN.Certificate.SharedKeys.v24794, maskMove566), (EN.Certificate.SharedKeys.v25325,
       maskMove1250)]⟩,
     ⟨(blockIndex 70), (blockIndex 187), mark70, mark187, template423, [
       (EN.Certificate.SharedKeys.v24797, maskMove566), (EN.Certificate.SharedKeys.v25329,
       maskMove1250)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), mark70, mark188, template424, [
       (EN.Certificate.SharedKeys.v24819, maskMove571), (EN.Certificate.SharedKeys.v25346,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), mark70, mark189, template424, [
       (EN.Certificate.SharedKeys.v24827, maskMove571), (EN.Certificate.SharedKeys.v25354,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), mark70, mark190, template424, [
       (EN.Certificate.SharedKeys.v24840, maskMove571), (EN.Certificate.SharedKeys.v25358,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), mark70, mark191, template424, [
       (EN.Certificate.SharedKeys.v24810, maskMove571), (EN.Certificate.SharedKeys.v25338,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), mark70, mark192, template424, [
       (EN.Certificate.SharedKeys.v24854, maskMove571), (EN.Certificate.SharedKeys.v25360,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), mark70, mark193, template424, [
       (EN.Certificate.SharedKeys.v24845, maskMove571), (EN.Certificate.SharedKeys.v25346,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), mark70, mark194, template424, [
       (EN.Certificate.SharedKeys.v24849, maskMove571), (EN.Certificate.SharedKeys.v25354,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), mark70, mark195, template424, [
       (EN.Certificate.SharedKeys.v24852, maskMove571), (EN.Certificate.SharedKeys.v25358,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), mark70, mark196, template425, [
       (EN.Certificate.SharedKeys.v24901, maskMove607), (EN.Certificate.SharedKeys.v25443,
       maskMove1284)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), mark70, mark197, template425, [
       (EN.Certificate.SharedKeys.v24893, maskMove607), (EN.Certificate.SharedKeys.v25437,
       maskMove1284)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), mark70, mark198, template425, [
       (EN.Certificate.SharedKeys.v24914, maskMove607), (EN.Certificate.SharedKeys.v25447,
       maskMove1284)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), mark70, mark199, template425, [
       (EN.Certificate.SharedKeys.v24929, maskMove607), (EN.Certificate.SharedKeys.v25449,
       maskMove1284)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), mark70, mark200, template425, [
       (EN.Certificate.SharedKeys.v24923, maskMove607), (EN.Certificate.SharedKeys.v25443,
       maskMove1286)]⟩] (by checked_rfl)

end Representatives8704

namespace Representatives8736


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 201), mark70, mark201, template425, [
      (EN.Certificate.SharedKeys.v24919, maskMove607), (EN.Certificate.SharedKeys.v25437,
      maskMove1286)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), mark70, mark202, template425, [
       (EN.Certificate.SharedKeys.v24926, maskMove607), (EN.Certificate.SharedKeys.v25447,
       maskMove1286)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), mark70, mark203, template426, [
       (EN.Certificate.SharedKeys.v24956, maskMove610), (EN.Certificate.SharedKeys.v25472,
       maskMove1288)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), mark70, mark204, template426, [
       (EN.Certificate.SharedKeys.v24948, maskMove610), (EN.Certificate.SharedKeys.v25466,
       maskMove1288)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), mark70, mark205, template426, [
       (EN.Certificate.SharedKeys.v24969, maskMove610), (EN.Certificate.SharedKeys.v25476,
       maskMove1288)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), mark70, mark206, template426, [
       (EN.Certificate.SharedKeys.v24939, maskMove610), (EN.Certificate.SharedKeys.v25456,
       maskMove1288)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), mark70, mark207, template426, [
       (EN.Certificate.SharedKeys.v24984, maskMove610), (EN.Certificate.SharedKeys.v25478,
       maskMove1288)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), mark70, mark208, template426, [
       (EN.Certificate.SharedKeys.v24978, maskMove610), (EN.Certificate.SharedKeys.v25472,
       maskMove1290)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), mark70, mark209, template426, [
       (EN.Certificate.SharedKeys.v24974, maskMove610), (EN.Certificate.SharedKeys.v25466,
       maskMove1290)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), mark70, mark210, template426, [
       (EN.Certificate.SharedKeys.v24981, maskMove610), (EN.Certificate.SharedKeys.v25476,
       maskMove1290)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), mark70, mark211, template427, [
       (EN.Certificate.SharedKeys.v25378, maskMove617), (EN.Certificate.SharedKeys.v25516,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), mark70, mark212, template427, [
       (EN.Certificate.SharedKeys.v25370, maskMove617), (EN.Certificate.SharedKeys.v25521,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), mark70, mark213, template427, [
       (EN.Certificate.SharedKeys.v25388, maskMove617), (EN.Certificate.SharedKeys.v25524,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), mark70, mark214, template427, [
       (EN.Certificate.SharedKeys.v25391, maskMove617), (EN.Certificate.SharedKeys.v25526,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), mark70, mark215, template427, [
       (EN.Certificate.SharedKeys.v25371, maskMove618), (EN.Certificate.SharedKeys.v25488,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), mark70, mark216, template427, [
       (EN.Certificate.SharedKeys.v25385, maskMove618), (EN.Certificate.SharedKeys.v25505,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), mark70, mark217, template427, [
       (EN.Certificate.SharedKeys.v25379, maskMove618), (EN.Certificate.SharedKeys.v25498,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), mark70, mark218, template427, [
       (EN.Certificate.SharedKeys.v25389, maskMove618), (EN.Certificate.SharedKeys.v25511,
       maskMove1298)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), mark70, mark219, template428, [
       (EN.Certificate.SharedKeys.v25414, maskMove620), (EN.Certificate.SharedKeys.v25574,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), mark70, mark220, template428, [
       (EN.Certificate.SharedKeys.v25406, maskMove620), (EN.Certificate.SharedKeys.v25579,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), mark70, mark221, template428, [
       (EN.Certificate.SharedKeys.v25424, maskMove620), (EN.Certificate.SharedKeys.v25582,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), mark70, mark222, template428, [
       (EN.Certificate.SharedKeys.v25397, maskMove620), (EN.Certificate.SharedKeys.v25537,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), mark70, mark223, template428, [
       (EN.Certificate.SharedKeys.v25427, maskMove620), (EN.Certificate.SharedKeys.v25584,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), mark70, mark224, template428, [
       (EN.Certificate.SharedKeys.v25407, maskMove621), (EN.Certificate.SharedKeys.v25546,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), mark70, mark225, template428, [
       (EN.Certificate.SharedKeys.v25421, maskMove621), (EN.Certificate.SharedKeys.v25563,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), mark70, mark226, template428, [
       (EN.Certificate.SharedKeys.v25415, maskMove621), (EN.Certificate.SharedKeys.v25556,
       maskMove1302)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), mark70, mark227, template428, [
       (EN.Certificate.SharedKeys.v25425, maskMove621), (EN.Certificate.SharedKeys.v25569,
       maskMove1302)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), mark71, mark71, template429, [
       (EN.Certificate.SharedKeys.v17056, maskMove269), (EN.Certificate.SharedKeys.v21927,
       maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), mark71, mark72, template429, [
       (EN.Certificate.SharedKeys.v17059, maskMove269), (EN.Certificate.SharedKeys.v21930,
       maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), mark71, mark73, template429, [
       (EN.Certificate.SharedKeys.v17061, maskMove269), (EN.Certificate.SharedKeys.v21931,
       maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), mark71, mark74, template429, [
       (EN.Certificate.SharedKeys.v17058, maskMove269), (EN.Certificate.SharedKeys.v21929,
       maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), mark71, mark75, template429, [
       (EN.Certificate.SharedKeys.v17057, maskMove270), (EN.Certificate.SharedKeys.v21928,
       maskMove923)]⟩] (by checked_rfl)

end Representatives8736

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
