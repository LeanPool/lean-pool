/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block313.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018


public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025


public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046



public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060



public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234


public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067



public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000

public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843



public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages

public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032

public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P047



public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470


public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536

public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539

public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P049

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8768


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 76), mark71, mark76, template429, [
      (EN.Certificate.SharedKeys.v17060, maskMove270), (EN.Certificate.SharedKeys.v21932,
      maskMove923)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), mark71, mark77, template430, [
       (EN.Certificate.SharedKeys.v18467, maskMove271), (EN.Certificate.SharedKeys.v22547,
       maskMove924)]⟩,
     ⟨(blockIndex 71), (blockIndex 78), mark71, mark78, template430, [
       (EN.Certificate.SharedKeys.v18471, maskMove271), (EN.Certificate.SharedKeys.v22549,
       maskMove924)]⟩,
     ⟨(blockIndex 71), (blockIndex 79), mark71, mark79, template430, [
       (EN.Certificate.SharedKeys.v18473, maskMove271), (EN.Certificate.SharedKeys.v22550,
       maskMove924)]⟩,
     ⟨(blockIndex 71), (blockIndex 80), mark71, mark80, template430, [
       (EN.Certificate.SharedKeys.v18472, maskMove271), (EN.Certificate.SharedKeys.v22548,
       maskMove924)]⟩,
     ⟨(blockIndex 71), (blockIndex 81), mark71, mark81, template430, [
       (EN.Certificate.SharedKeys.v18470, maskMove271), (EN.Certificate.SharedKeys.v22550,
       maskMove925)]⟩,
     ⟨(blockIndex 71), (blockIndex 82), mark71, mark82, template430, [
       (EN.Certificate.SharedKeys.v18468, maskMove271), (EN.Certificate.SharedKeys.v22548,
       maskMove925)]⟩,
     ⟨(blockIndex 71), (blockIndex 83), mark71, mark83, template430, [
       (EN.Certificate.SharedKeys.v18474, maskMove271), (EN.Certificate.SharedKeys.v22551,
       maskMove925)]⟩,
     ⟨(blockIndex 71), (blockIndex 84), mark71, mark84, template431, [
       (EN.Certificate.SharedKeys.v24627, maskMove279), (EN.Certificate.SharedKeys.v26061,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 85), mark71, mark85, template431, [
       (EN.Certificate.SharedKeys.v24630, maskMove279), (EN.Certificate.SharedKeys.v26062,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 86), mark71, mark86, template431, [
       (EN.Certificate.SharedKeys.v24633, maskMove279), (EN.Certificate.SharedKeys.v26063,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 87), mark71, mark87, template431, [
       (EN.Certificate.SharedKeys.v24628, maskMove279), (EN.Certificate.SharedKeys.v26069,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 88), mark71, mark88, template431, [
       (EN.Certificate.SharedKeys.v24634, maskMove279), (EN.Certificate.SharedKeys.v26065,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 89), mark71, mark89, template431, [
       (EN.Certificate.SharedKeys.v24631, maskMove279), (EN.Certificate.SharedKeys.v26066,
       maskMove934)]⟩,
     ⟨(blockIndex 71), (blockIndex 90), mark71, mark90, template432, [
       (EN.Certificate.SharedKeys.v25641, maskMove283), (EN.Certificate.SharedKeys.v26116,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 91), mark71, mark91, template432, [
       (EN.Certificate.SharedKeys.v25642, maskMove283), (EN.Certificate.SharedKeys.v26117,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 92), mark71, mark92, template432, [
       (EN.Certificate.SharedKeys.v25643, maskMove283), (EN.Certificate.SharedKeys.v26118,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 93), mark71, mark93, template432, [
       (EN.Certificate.SharedKeys.v25642, maskMove284), (EN.Certificate.SharedKeys.v26107,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 94), mark71, mark94, template432, [
       (EN.Certificate.SharedKeys.v25644, maskMove283), (EN.Certificate.SharedKeys.v26124,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 95), mark71, mark95, template432, [
       (EN.Certificate.SharedKeys.v25646, maskMove284), (EN.Certificate.SharedKeys.v26120,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 96), mark71, mark96, template432, [
       (EN.Certificate.SharedKeys.v25645, maskMove283), (EN.Certificate.SharedKeys.v26121,
       maskMove936)]⟩,
     ⟨(blockIndex 71), (blockIndex 97), mark71, mark97, template433, [
       (EN.Certificate.SharedKeys.v24756, maskMove292), (EN.Certificate.SharedKeys.v26597,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 98), mark71, mark98, template433, [
       (EN.Certificate.SharedKeys.v24760, maskMove292), (EN.Certificate.SharedKeys.v26598,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 99), mark71, mark99, template433, [
       (EN.Certificate.SharedKeys.v24763, maskMove292), (EN.Certificate.SharedKeys.v26599,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 100), mark71, mark100, template433, [
       (EN.Certificate.SharedKeys.v24758, maskMove292), (EN.Certificate.SharedKeys.v26605,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 101), mark71, mark101, template433, [
       (EN.Certificate.SharedKeys.v24757, maskMove292), (EN.Certificate.SharedKeys.v26600,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 102), mark71, mark102, template433, [
       (EN.Certificate.SharedKeys.v24764, maskMove292), (EN.Certificate.SharedKeys.v26603,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 103), mark71, mark103, template433, [
       (EN.Certificate.SharedKeys.v24761, maskMove292), (EN.Certificate.SharedKeys.v26602,
       maskMove946)]⟩,
     ⟨(blockIndex 71), (blockIndex 104), mark71, mark104, template434, [
       (EN.Certificate.SharedKeys.v25783, maskMove294), (EN.Certificate.SharedKeys.v26663,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 105), mark71, mark105, template434, [
       (EN.Certificate.SharedKeys.v25785, maskMove294), (EN.Certificate.SharedKeys.v26664,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 106), mark71, mark106, template434, [
       (EN.Certificate.SharedKeys.v25786, maskMove294), (EN.Certificate.SharedKeys.v26665,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 107), mark71, mark107, template434, [
       (EN.Certificate.SharedKeys.v25784, maskMove294), (EN.Certificate.SharedKeys.v26653,
       maskMove948)]⟩] (by checked_rfl)

end Representatives8768

namespace Representatives8800


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 108), mark71, mark108, template434, [
      (EN.Certificate.SharedKeys.v25789, maskMove294), (EN.Certificate.SharedKeys.v26671,
      maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 109), mark71, mark109, template434, [
       (EN.Certificate.SharedKeys.v25787, maskMove294), (EN.Certificate.SharedKeys.v26666,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), mark71, mark110, template434, [
       (EN.Certificate.SharedKeys.v25791, maskMove294), (EN.Certificate.SharedKeys.v26669,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), mark71, mark111, template434, [
       (EN.Certificate.SharedKeys.v25790, maskMove294), (EN.Certificate.SharedKeys.v26668,
       maskMove948)]⟩,
     ⟨(blockIndex 71), (blockIndex 127), mark71, mark127, template435, [
       (EN.Certificate.SharedKeys.v18277, maskMove407), (EN.Certificate.SharedKeys.v25641,
       maskMove1039)]⟩,
     ⟨(blockIndex 71), (blockIndex 128), mark71, mark128, template435, [
       (EN.Certificate.SharedKeys.v18280, maskMove407), (EN.Certificate.SharedKeys.v25644,
       maskMove1038)]⟩,
     ⟨(blockIndex 71), (blockIndex 129), mark71, mark129, template435, [
       (EN.Certificate.SharedKeys.v18280, maskMove408), (EN.Certificate.SharedKeys.v25644,
       maskMove1039)]⟩,
     ⟨(blockIndex 71), (blockIndex 130), mark71, mark130, template435, [
       (EN.Certificate.SharedKeys.v18279, maskMove407), (EN.Certificate.SharedKeys.v25643,
       maskMove1039)]⟩,
     ⟨(blockIndex 71), (blockIndex 131), mark71, mark131, template435, [
       (EN.Certificate.SharedKeys.v18278, maskMove407), (EN.Certificate.SharedKeys.v25642,
       maskMove1038)]⟩,
     ⟨(blockIndex 71), (blockIndex 132), mark71, mark132, template435, [
       (EN.Certificate.SharedKeys.v18281, maskMove408), (EN.Certificate.SharedKeys.v25646,
       maskMove1038)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), mark71, mark133, template436, [
       (EN.Certificate.SharedKeys.v22226, maskMove409), (EN.Certificate.SharedKeys.v25783,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 134), mark71, mark134, template436, [
       (EN.Certificate.SharedKeys.v22230, maskMove409), (EN.Certificate.SharedKeys.v25788,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 135), mark71, mark135, template436, [
       (EN.Certificate.SharedKeys.v22233, maskMove409), (EN.Certificate.SharedKeys.v25789,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), mark71, mark136, template436, [
       (EN.Certificate.SharedKeys.v22232, maskMove409), (EN.Certificate.SharedKeys.v25787,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), mark71, mark137, template436, [
       (EN.Certificate.SharedKeys.v22229, maskMove409), (EN.Certificate.SharedKeys.v25786,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), mark71, mark138, template436, [
       (EN.Certificate.SharedKeys.v22227, maskMove409), (EN.Certificate.SharedKeys.v25784,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), mark71, mark139, template436, [
       (EN.Certificate.SharedKeys.v22234, maskMove409), (EN.Certificate.SharedKeys.v25791,
       maskMove1040)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), mark71, mark140, template437, [
       (EN.Certificate.SharedKeys.v27444, maskMove421), (EN.Certificate.SharedKeys.v27757,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), mark71, mark141, template437, [
       (EN.Certificate.SharedKeys.v27445, maskMove421), (EN.Certificate.SharedKeys.v27758,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), mark71, mark142, template437, [
       (EN.Certificate.SharedKeys.v27446, maskMove421), (EN.Certificate.SharedKeys.v27759,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), mark71, mark143, template437, [
       (EN.Certificate.SharedKeys.v27446, maskMove422), (EN.Certificate.SharedKeys.v27765,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), mark71, mark144, template437, [
       (EN.Certificate.SharedKeys.v27447, maskMove421), (EN.Certificate.SharedKeys.v27761,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), mark71, mark145, template437, [
       (EN.Certificate.SharedKeys.v27447, maskMove422), (EN.Certificate.SharedKeys.v27762,
       maskMove1053)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), mark71, mark146, template438, [
       (EN.Certificate.SharedKeys.v27474, maskMove424), (EN.Certificate.SharedKeys.v27788,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), mark71, mark147, template438, [
       (EN.Certificate.SharedKeys.v27475, maskMove424), (EN.Certificate.SharedKeys.v27789,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), mark71, mark148, template438, [
       (EN.Certificate.SharedKeys.v27476, maskMove424), (EN.Certificate.SharedKeys.v27790,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 149), mark71, mark149, template438, [
       (EN.Certificate.SharedKeys.v27466, maskMove424), (EN.Certificate.SharedKeys.v27783,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), mark71, mark150, template438, [
       (EN.Certificate.SharedKeys.v27481, maskMove424), (EN.Certificate.SharedKeys.v27796,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), mark71, mark151, template438, [
       (EN.Certificate.SharedKeys.v27477, maskMove424), (EN.Certificate.SharedKeys.v27792,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), mark71, mark152, template438, [
       (EN.Certificate.SharedKeys.v27478, maskMove424), (EN.Certificate.SharedKeys.v27793,
       maskMove1056)]⟩,
     ⟨(blockIndex 71), (blockIndex 153), mark71, mark153, template439, [
       (EN.Certificate.SharedKeys.v27474, maskMove432), (EN.Certificate.SharedKeys.v27847,
       maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 154), mark71, mark154, template439, [
       (EN.Certificate.SharedKeys.v27479, maskMove432), (EN.Certificate.SharedKeys.v27848,
       maskMove1065)]⟩] (by checked_rfl)

end Representatives8800

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8832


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
    [⟨(blockIndex 71), (blockIndex 155), mark71, mark155, template439, [
      (EN.Certificate.SharedKeys.v27481, maskMove432), (EN.Certificate.SharedKeys.v27849,
      maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), mark71, mark156, template439, [
       (EN.Certificate.SharedKeys.v27476, maskMove432), (EN.Certificate.SharedKeys.v27851,
       maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 157), mark71, mark157, template439, [
       (EN.Certificate.SharedKeys.v27466, maskMove432), (EN.Certificate.SharedKeys.v27817,
       maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 158), mark71, mark158, template439, [
       (EN.Certificate.SharedKeys.v27478, maskMove432), (EN.Certificate.SharedKeys.v27834,
       maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 159), mark71, mark159, template439, [
       (EN.Certificate.SharedKeys.v27477, maskMove432), (EN.Certificate.SharedKeys.v27841,
       maskMove1065)]⟩,
     ⟨(blockIndex 71), (blockIndex 160), mark71, mark160, template440, [
       (EN.Certificate.SharedKeys.v27744, maskMove434), (EN.Certificate.SharedKeys.v27913,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 161), mark71, mark161, template440, [
       (EN.Certificate.SharedKeys.v27745, maskMove434), (EN.Certificate.SharedKeys.v27914,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 162), mark71, mark162, template440, [
       (EN.Certificate.SharedKeys.v27746, maskMove434), (EN.Certificate.SharedKeys.v27915,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 163), mark71, mark163, template440, [
       (EN.Certificate.SharedKeys.v27730, maskMove434), (EN.Certificate.SharedKeys.v27873,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 164), mark71, mark164, template440, [
       (EN.Certificate.SharedKeys.v27746, maskMove435), (EN.Certificate.SharedKeys.v27917,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 165), mark71, mark165, template440, [
       (EN.Certificate.SharedKeys.v27730, maskMove435), (EN.Certificate.SharedKeys.v27883,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 166), mark71, mark166, template440, [
       (EN.Certificate.SharedKeys.v27738, maskMove434), (EN.Certificate.SharedKeys.v27900,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 167), mark71, mark167, template440, [
       (EN.Certificate.SharedKeys.v27738, maskMove435), (EN.Certificate.SharedKeys.v27907,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 168), mark71, mark168, template441, [
       (EN.Certificate.SharedKeys.v19017, maskMove558), (EN.Certificate.SharedKeys.v26061,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 169), mark71, mark169, template441, [
       (EN.Certificate.SharedKeys.v19020, maskMove558), (EN.Certificate.SharedKeys.v26067,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 170), mark71, mark170, template441, [
       (EN.Certificate.SharedKeys.v19023, maskMove558), (EN.Certificate.SharedKeys.v26069,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 171), mark71, mark171, template441, [
       (EN.Certificate.SharedKeys.v19019, maskMove558), (EN.Certificate.SharedKeys.v26063,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 172), mark71, mark172, template441, [
       (EN.Certificate.SharedKeys.v19021, maskMove558), (EN.Certificate.SharedKeys.v26064,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 173), mark71, mark173, template441, [
       (EN.Certificate.SharedKeys.v19024, maskMove558), (EN.Certificate.SharedKeys.v26065,
       maskMove1243)]⟩,
     ⟨(blockIndex 71), (blockIndex 174), mark71, mark174, template442, [
       (EN.Certificate.SharedKeys.v22709, maskMove560), (EN.Certificate.SharedKeys.v26597,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 175), mark71, mark175, template442, [
       (EN.Certificate.SharedKeys.v22712, maskMove560), (EN.Certificate.SharedKeys.v26604,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 176), mark71, mark176, template442, [
       (EN.Certificate.SharedKeys.v22716, maskMove560), (EN.Certificate.SharedKeys.v26605,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 177), mark71, mark177, template442, [
       (EN.Certificate.SharedKeys.v22715, maskMove560), (EN.Certificate.SharedKeys.v26600,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 178), mark71, mark178, template442, [
       (EN.Certificate.SharedKeys.v22711, maskMove560), (EN.Certificate.SharedKeys.v26599,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 179), mark71, mark179, template442, [
       (EN.Certificate.SharedKeys.v22713, maskMove560), (EN.Certificate.SharedKeys.v26601,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 180), mark71, mark180, template442, [
       (EN.Certificate.SharedKeys.v22717, maskMove560), (EN.Certificate.SharedKeys.v26603,
       maskMove1245)]⟩,
     ⟨(blockIndex 71), (blockIndex 181), mark71, mark181, template443, [
       (EN.Certificate.SharedKeys.v19198, maskMove572), (EN.Certificate.SharedKeys.v26116,
       maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), mark71, mark182, template443, [
       (EN.Certificate.SharedKeys.v19202, maskMove572), (EN.Certificate.SharedKeys.v26122,
       maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), mark71, mark183, template443, [
       (EN.Certificate.SharedKeys.v19205, maskMove572), (EN.Certificate.SharedKeys.v26124,
       maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), mark71, mark184, template443, [
       (EN.Certificate.SharedKeys.v19201, maskMove572), (EN.Certificate.SharedKeys.v26118,
       maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), mark71, mark185, template443, [
       (EN.Certificate.SharedKeys.v19199, maskMove572), (EN.Certificate.SharedKeys.v26107,
       maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 186), mark71, mark186, template443, [
       (EN.Certificate.SharedKeys.v19203, maskMove572), (EN.Certificate.SharedKeys.v26119,
       maskMove1257)]⟩] (by checked_rfl)

end Representatives8832

namespace Representatives8864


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
    [⟨(blockIndex 71), (blockIndex 187), mark71, mark187, template443, [
      (EN.Certificate.SharedKeys.v19206, maskMove572), (EN.Certificate.SharedKeys.v26120,
      maskMove1257)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), mark71, mark188, template444, [
       (EN.Certificate.SharedKeys.v22809, maskMove575), (EN.Certificate.SharedKeys.v26663,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 189), mark71, mark189, template444, [
       (EN.Certificate.SharedKeys.v22813, maskMove575), (EN.Certificate.SharedKeys.v26670,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 190), mark71, mark190, template444, [
       (EN.Certificate.SharedKeys.v22817, maskMove575), (EN.Certificate.SharedKeys.v26671,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 191), mark71, mark191, template444, [
       (EN.Certificate.SharedKeys.v22816, maskMove575), (EN.Certificate.SharedKeys.v26666,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 192), mark71, mark192, template444, [
       (EN.Certificate.SharedKeys.v22812, maskMove575), (EN.Certificate.SharedKeys.v26665,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 193), mark71, mark193, template444, [
       (EN.Certificate.SharedKeys.v22810, maskMove575), (EN.Certificate.SharedKeys.v26653,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 194), mark71, mark194, template444, [
       (EN.Certificate.SharedKeys.v22814, maskMove575), (EN.Certificate.SharedKeys.v26667,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 195), mark71, mark195, template444, [
       (EN.Certificate.SharedKeys.v22818, maskMove575), (EN.Certificate.SharedKeys.v26669,
       maskMove1260)]⟩,
     ⟨(blockIndex 71), (blockIndex 196), mark71, mark196, template445, [
       (EN.Certificate.SharedKeys.v27757, maskMove612), (EN.Certificate.SharedKeys.v27952,
       maskMove1291)]⟩,
     ⟨(blockIndex 71), (blockIndex 197), mark71, mark197, template445, [
       (EN.Certificate.SharedKeys.v27763, maskMove612), (EN.Certificate.SharedKeys.v27953,
       maskMove1291)]⟩,
     ⟨(blockIndex 71), (blockIndex 198), mark71, mark198, template445, [
       (EN.Certificate.SharedKeys.v27765, maskMove612), (EN.Certificate.SharedKeys.v27954,
       maskMove1291)]⟩,
     ⟨(blockIndex 71), (blockIndex 199), mark71, mark199, template445, [
       (EN.Certificate.SharedKeys.v27759, maskMove612), (EN.Certificate.SharedKeys.v27954,
       maskMove1292)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), mark71, mark200, template445, [
       (EN.Certificate.SharedKeys.v27762, maskMove612), (EN.Certificate.SharedKeys.v27946,
       maskMove1291)]⟩,
     ⟨(blockIndex 71), (blockIndex 201), mark71, mark201, template445, [
       (EN.Certificate.SharedKeys.v27760, maskMove612), (EN.Certificate.SharedKeys.v27938,
       maskMove1292)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), mark71, mark202, template445, [
       (EN.Certificate.SharedKeys.v27761, maskMove612), (EN.Certificate.SharedKeys.v27946,
       maskMove1292)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), mark71, mark203, template446, [
       (EN.Certificate.SharedKeys.v27847, maskMove614), (EN.Certificate.SharedKeys.v28010,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), mark71, mark204, template446, [
       (EN.Certificate.SharedKeys.v27850, maskMove614), (EN.Certificate.SharedKeys.v28011,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 205), mark71, mark205, template446, [
       (EN.Certificate.SharedKeys.v27851, maskMove614), (EN.Certificate.SharedKeys.v28012,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), mark71, mark206, template446, [
       (EN.Certificate.SharedKeys.v27817, maskMove614), (EN.Certificate.SharedKeys.v27970,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 207), mark71, mark207, template446, [
       (EN.Certificate.SharedKeys.v27849, maskMove614), (EN.Certificate.SharedKeys.v28014,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), mark71, mark208, template446, [
       (EN.Certificate.SharedKeys.v27841, maskMove614), (EN.Certificate.SharedKeys.v27997,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), mark71, mark209, template446, [
       (EN.Certificate.SharedKeys.v27826, maskMove614), (EN.Certificate.SharedKeys.v27989,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), mark71, mark210, template446, [
       (EN.Certificate.SharedKeys.v27834, maskMove614), (EN.Certificate.SharedKeys.v28004,
       maskMove1294)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), mark71, mark211, template447, [
       (EN.Certificate.SharedKeys.v27788, maskMove623), (EN.Certificate.SharedKeys.v28010,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 212), mark71, mark212, template447, [
       (EN.Certificate.SharedKeys.v27794, maskMove623), (EN.Certificate.SharedKeys.v28013,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 213), mark71, mark213, template447, [
       (EN.Certificate.SharedKeys.v27796, maskMove623), (EN.Certificate.SharedKeys.v28014,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), mark71, mark214, template447, [
       (EN.Certificate.SharedKeys.v27790, maskMove623), (EN.Certificate.SharedKeys.v28012,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), mark71, mark215, template447, [
       (EN.Certificate.SharedKeys.v27783, maskMove623), (EN.Certificate.SharedKeys.v27970,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), mark71, mark216, template447, [
       (EN.Certificate.SharedKeys.v27793, maskMove623), (EN.Certificate.SharedKeys.v28004,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), mark71, mark217, template447, [
       (EN.Certificate.SharedKeys.v27791, maskMove623), (EN.Certificate.SharedKeys.v27980,
       maskMove1304)]⟩,
     ⟨(blockIndex 71), (blockIndex 218), mark71, mark218, template447, [
       (EN.Certificate.SharedKeys.v27792, maskMove623), (EN.Certificate.SharedKeys.v27997,
       maskMove1304)]⟩] (by checked_rfl)

end Representatives8864

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8896


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 219), mark71, mark219, template448, [
      (EN.Certificate.SharedKeys.v27913, maskMove625), (EN.Certificate.SharedKeys.v28061,
      maskMove1306)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), mark71, mark220, template448, [
       (EN.Certificate.SharedKeys.v27916, maskMove625), (EN.Certificate.SharedKeys.v28062,
       maskMove1306)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), mark71, mark221, template448, [
       (EN.Certificate.SharedKeys.v27917, maskMove625), (EN.Certificate.SharedKeys.v28063,
       maskMove1306)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), mark71, mark222, template448, [
       (EN.Certificate.SharedKeys.v27883, maskMove625), (EN.Certificate.SharedKeys.v28037,
       maskMove1306)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), mark71, mark223, template448, [
       (EN.Certificate.SharedKeys.v27915, maskMove625), (EN.Certificate.SharedKeys.v28063,
       maskMove1307)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), mark71, mark224, template448, [
       (EN.Certificate.SharedKeys.v27873, maskMove625), (EN.Certificate.SharedKeys.v28037,
       maskMove1307)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), mark71, mark225, template448, [
       (EN.Certificate.SharedKeys.v27907, maskMove625), (EN.Certificate.SharedKeys.v28055,
       maskMove1306)]⟩,
     ⟨(blockIndex 71), (blockIndex 226), mark71, mark226, template448, [
       (EN.Certificate.SharedKeys.v27892, maskMove625), (EN.Certificate.SharedKeys.v28047,
       maskMove1307)]⟩,
     ⟨(blockIndex 71), (blockIndex 227), mark71, mark227, template448, [
       (EN.Certificate.SharedKeys.v27900, maskMove625), (EN.Certificate.SharedKeys.v28055,
       maskMove1307)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template429, [
       (EN.Certificate.SharedKeys.v17073, maskMove269), (EN.Certificate.SharedKeys.v21947,
       maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template429, [
       (EN.Certificate.SharedKeys.v17075, maskMove269), (EN.Certificate.SharedKeys.v21948,
       maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template429, [
       (EN.Certificate.SharedKeys.v17070, maskMove269), (EN.Certificate.SharedKeys.v21943,
       maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template429, [
       (EN.Certificate.SharedKeys.v17065, maskMove270), (EN.Certificate.SharedKeys.v21937,
       maskMove923)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template429, [
       (EN.Certificate.SharedKeys.v17074, maskMove270), (EN.Certificate.SharedKeys.v21949,
       maskMove923)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), mark72, mark77, template430, [
       (EN.Certificate.SharedKeys.v18471, maskMove271), (EN.Certificate.SharedKeys.v22549,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 78), mark72, mark78, template430, [
       (EN.Certificate.SharedKeys.v18497, maskMove271), (EN.Certificate.SharedKeys.v22562,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), mark72, mark79, template430, [
       (EN.Certificate.SharedKeys.v18499, maskMove271), (EN.Certificate.SharedKeys.v22563,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), mark72, mark80, template430, [
       (EN.Certificate.SharedKeys.v18498, maskMove271), (EN.Certificate.SharedKeys.v22554,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), mark72, mark81, template430, [
       (EN.Certificate.SharedKeys.v18492, maskMove271), (EN.Certificate.SharedKeys.v22565,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), mark72, mark82, template430, [
       (EN.Certificate.SharedKeys.v18479, maskMove271), (EN.Certificate.SharedKeys.v22557,
       maskMove925)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), mark72, mark83, template430, [
       (EN.Certificate.SharedKeys.v18500, maskMove271), (EN.Certificate.SharedKeys.v22567,
       maskMove924)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), mark72, mark84, template431, [
       (EN.Certificate.SharedKeys.v24630, maskMove279), (EN.Certificate.SharedKeys.v26062,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), mark72, mark85, template431, [
       (EN.Certificate.SharedKeys.v24627, maskMove280), (EN.Certificate.SharedKeys.v26070,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), mark72, mark86, template431, [
       (EN.Certificate.SharedKeys.v24633, maskMove280), (EN.Certificate.SharedKeys.v26071,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), mark72, mark87, template431, [
       (EN.Certificate.SharedKeys.v24631, maskMove280), (EN.Certificate.SharedKeys.v26077,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), mark72, mark88, template431, [
       (EN.Certificate.SharedKeys.v24634, maskMove280), (EN.Certificate.SharedKeys.v26073,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 89), mark72, mark89, template431, [
       (EN.Certificate.SharedKeys.v24628, maskMove280), (EN.Certificate.SharedKeys.v26074,
       maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), mark72, mark90, template432, [
       (EN.Certificate.SharedKeys.v25642, maskMove283), (EN.Certificate.SharedKeys.v26117,
       maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), mark72, mark91, template432, [
       (EN.Certificate.SharedKeys.v25647, maskMove283), (EN.Certificate.SharedKeys.v26125,
       maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), mark72, mark92, template432, [
       (EN.Certificate.SharedKeys.v25649, maskMove283), (EN.Certificate.SharedKeys.v26126,
       maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), mark72, mark93, template432, [
       (EN.Certificate.SharedKeys.v25648, maskMove283), (EN.Certificate.SharedKeys.v26108,
       maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), mark72, mark94, template432, [
       (EN.Certificate.SharedKeys.v25650, maskMove283), (EN.Certificate.SharedKeys.v26132,
       maskMove936)]⟩] (by checked_rfl)

end Representatives8896

namespace Representatives8928


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 95), mark72, mark95, template432, [
      (EN.Certificate.SharedKeys.v25654, maskMove283), (EN.Certificate.SharedKeys.v26128,
      maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 96), mark72, mark96, template432, [
       (EN.Certificate.SharedKeys.v25652, maskMove283), (EN.Certificate.SharedKeys.v26129,
       maskMove936)]⟩,
     ⟨(blockIndex 72), (blockIndex 97), mark72, mark97, template433, [
       (EN.Certificate.SharedKeys.v24760, maskMove292), (EN.Certificate.SharedKeys.v26598,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 98), mark72, mark98, template433, [
       (EN.Certificate.SharedKeys.v24786, maskMove292), (EN.Certificate.SharedKeys.v26607,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 99), mark72, mark99, template433, [
       (EN.Certificate.SharedKeys.v24789, maskMove292), (EN.Certificate.SharedKeys.v26608,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 100), mark72, mark100, template433, [
       (EN.Certificate.SharedKeys.v24775, maskMove292), (EN.Certificate.SharedKeys.v26614,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 101), mark72, mark101, template433, [
       (EN.Certificate.SharedKeys.v24768, maskMove292), (EN.Certificate.SharedKeys.v26609,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 102), mark72, mark102, template433, [
       (EN.Certificate.SharedKeys.v24790, maskMove292), (EN.Certificate.SharedKeys.v26612,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 103), mark72, mark103, template433, [
       (EN.Certificate.SharedKeys.v24787, maskMove292), (EN.Certificate.SharedKeys.v26611,
       maskMove946)]⟩,
     ⟨(blockIndex 72), (blockIndex 104), mark72, mark104, template434, [
       (EN.Certificate.SharedKeys.v25785, maskMove294), (EN.Certificate.SharedKeys.v26664,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 105), mark72, mark105, template434, [
       (EN.Certificate.SharedKeys.v25802, maskMove294), (EN.Certificate.SharedKeys.v26673,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 106), mark72, mark106, template434, [
       (EN.Certificate.SharedKeys.v25803, maskMove294), (EN.Certificate.SharedKeys.v26674,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 107), mark72, mark107, template434, [
       (EN.Certificate.SharedKeys.v25794, maskMove294), (EN.Certificate.SharedKeys.v26654,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 108), mark72, mark108, template434, [
       (EN.Certificate.SharedKeys.v25806, maskMove294), (EN.Certificate.SharedKeys.v26680,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 109), mark72, mark109, template434, [
       (EN.Certificate.SharedKeys.v25804, maskMove294), (EN.Certificate.SharedKeys.v26675,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), mark72, mark110, template434, [
       (EN.Certificate.SharedKeys.v25808, maskMove294), (EN.Certificate.SharedKeys.v26678,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), mark72, mark111, template434, [
       (EN.Certificate.SharedKeys.v25807, maskMove294), (EN.Certificate.SharedKeys.v26677,
       maskMove948)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), mark72, mark128, template435, [
       (EN.Certificate.SharedKeys.v18292, maskMove407), (EN.Certificate.SharedKeys.v25659,
       maskMove1038)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), mark72, mark129, template435, [
       (EN.Certificate.SharedKeys.v18294, maskMove407), (EN.Certificate.SharedKeys.v25660,
       maskMove1039)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), mark72, mark130, template435, [
       (EN.Certificate.SharedKeys.v18290, maskMove407), (EN.Certificate.SharedKeys.v25656,
       maskMove1038)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), mark72, mark131, template435, [
       (EN.Certificate.SharedKeys.v18285, maskMove407), (EN.Certificate.SharedKeys.v25650,
       maskMove1038)]⟩,
     ⟨(blockIndex 72), (blockIndex 132), mark72, mark132, template435, [
       (EN.Certificate.SharedKeys.v18295, maskMove407), (EN.Certificate.SharedKeys.v25662,
       maskMove1038)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), mark72, mark133, template436, [
       (EN.Certificate.SharedKeys.v22230, maskMove409), (EN.Certificate.SharedKeys.v25788,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), mark72, mark134, template436, [
       (EN.Certificate.SharedKeys.v22256, maskMove409), (EN.Certificate.SharedKeys.v25823,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), mark72, mark135, template436, [
       (EN.Certificate.SharedKeys.v22259, maskMove409), (EN.Certificate.SharedKeys.v25824,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), mark72, mark136, template436, [
       (EN.Certificate.SharedKeys.v22258, maskMove409), (EN.Certificate.SharedKeys.v25818,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), mark72, mark137, template436, [
       (EN.Certificate.SharedKeys.v22251, maskMove409), (EN.Certificate.SharedKeys.v25812,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), mark72, mark138, template436, [
       (EN.Certificate.SharedKeys.v22238, maskMove409), (EN.Certificate.SharedKeys.v25797,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), mark72, mark139, template436, [
       (EN.Certificate.SharedKeys.v22260, maskMove409), (EN.Certificate.SharedKeys.v25826,
       maskMove1040)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), mark72, mark140, template437, [
       (EN.Certificate.SharedKeys.v27445, maskMove421), (EN.Certificate.SharedKeys.v27758,
       maskMove1053)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), mark72, mark141, template437, [
       (EN.Certificate.SharedKeys.v27449, maskMove421), (EN.Certificate.SharedKeys.v27766,
       maskMove1053)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), mark72, mark142, template437, [
       (EN.Certificate.SharedKeys.v27450, maskMove421), (EN.Certificate.SharedKeys.v27767,
       maskMove1053)]⟩] (by checked_rfl)

end Representatives8928

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives8960


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 72), (blockIndex 143), mark72, mark143, template437, [
      (EN.Certificate.SharedKeys.v27455, maskMove421), (EN.Certificate.SharedKeys.v27772,
      maskMove1053)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), mark72, mark144, template437, [
       (EN.Certificate.SharedKeys.v27451, maskMove421), (EN.Certificate.SharedKeys.v27768,
       maskMove1053)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), mark72, mark145, template437, [
       (EN.Certificate.SharedKeys.v27452, maskMove421), (EN.Certificate.SharedKeys.v27769,
       maskMove1053)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), mark72, mark146, template438, [
       (EN.Certificate.SharedKeys.v27475, maskMove424), (EN.Certificate.SharedKeys.v27789,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), mark72, mark147, template438, [
       (EN.Certificate.SharedKeys.v27482, maskMove424), (EN.Certificate.SharedKeys.v27797,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), mark72, mark148, template438, [
       (EN.Certificate.SharedKeys.v27483, maskMove424), (EN.Certificate.SharedKeys.v27798,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), mark72, mark149, template438, [
       (EN.Certificate.SharedKeys.v27467, maskMove424), (EN.Certificate.SharedKeys.v27784,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), mark72, mark150, template438, [
       (EN.Certificate.SharedKeys.v27488, maskMove424), (EN.Certificate.SharedKeys.v27803,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template438, [
       (EN.Certificate.SharedKeys.v27484, maskMove424), (EN.Certificate.SharedKeys.v27799,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), mark72, mark152, template438, [
       (EN.Certificate.SharedKeys.v27485, maskMove424), (EN.Certificate.SharedKeys.v27800,
       maskMove1056)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), mark72, mark153, template439, [
       (EN.Certificate.SharedKeys.v27479, maskMove432), (EN.Certificate.SharedKeys.v27848,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), mark72, mark154, template439, [
       (EN.Certificate.SharedKeys.v27504, maskMove432), (EN.Certificate.SharedKeys.v27853,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), mark72, mark155, template439, [
       (EN.Certificate.SharedKeys.v27506, maskMove432), (EN.Certificate.SharedKeys.v27854,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), mark72, mark156, template439, [
       (EN.Certificate.SharedKeys.v27492, maskMove432), (EN.Certificate.SharedKeys.v27856,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), mark72, mark157, template439, [
       (EN.Certificate.SharedKeys.v27471, maskMove432), (EN.Certificate.SharedKeys.v27818,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), mark72, mark158, template439, [
       (EN.Certificate.SharedKeys.v27501, maskMove432), (EN.Certificate.SharedKeys.v27835,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), mark72, mark159, template439, [
       (EN.Certificate.SharedKeys.v27497, maskMove432), (EN.Certificate.SharedKeys.v27842,
       maskMove1065)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), mark72, mark160, template440, [
       (EN.Certificate.SharedKeys.v27745, maskMove434), (EN.Certificate.SharedKeys.v27914,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), mark72, mark161, template440, [
       (EN.Certificate.SharedKeys.v27748, maskMove434), (EN.Certificate.SharedKeys.v27919,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), mark72, mark162, template440, [
       (EN.Certificate.SharedKeys.v27749, maskMove434), (EN.Certificate.SharedKeys.v27920,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), mark72, mark163, template440, [
       (EN.Certificate.SharedKeys.v27731, maskMove434), (EN.Certificate.SharedKeys.v27874,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), mark72, mark164, template440, [
       (EN.Certificate.SharedKeys.v27751, maskMove434), (EN.Certificate.SharedKeys.v27922,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), mark72, mark165, template440, [
       (EN.Certificate.SharedKeys.v27733, maskMove435), (EN.Certificate.SharedKeys.v27884,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), mark72, mark166, template440, [
       (EN.Certificate.SharedKeys.v27739, maskMove434), (EN.Certificate.SharedKeys.v27901,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), mark72, mark167, template440, [
       (EN.Certificate.SharedKeys.v27741, maskMove435), (EN.Certificate.SharedKeys.v27908,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), mark72, mark168, template441, [
       (EN.Certificate.SharedKeys.v19020, maskMove558), (EN.Certificate.SharedKeys.v26067,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 169), mark72, mark169, template441, [
       (EN.Certificate.SharedKeys.v19038, maskMove558), (EN.Certificate.SharedKeys.v26100,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 170), mark72, mark170, template441, [
       (EN.Certificate.SharedKeys.v19041, maskMove558), (EN.Certificate.SharedKeys.v26102,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), mark72, mark171, template441, [
       (EN.Certificate.SharedKeys.v19033, maskMove558), (EN.Certificate.SharedKeys.v26082,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), mark72, mark172, template441, [
       (EN.Certificate.SharedKeys.v19039, maskMove558), (EN.Certificate.SharedKeys.v26088,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), mark72, mark173, template441, [
       (EN.Certificate.SharedKeys.v19042, maskMove558), (EN.Certificate.SharedKeys.v26093,
       maskMove1243)]⟩,
     ⟨(blockIndex 72), (blockIndex 174), mark72, mark174, template442, [
       (EN.Certificate.SharedKeys.v22712, maskMove560), (EN.Certificate.SharedKeys.v26604,
       maskMove1245)]⟩] (by checked_rfl)

end Representatives8960

namespace Representatives8992


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 72), (blockIndex 175), mark72, mark175, template442, [
      (EN.Certificate.SharedKeys.v22733, maskMove560), (EN.Certificate.SharedKeys.v26646,
      maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), mark72, mark176, template442, [
       (EN.Certificate.SharedKeys.v22737, maskMove560), (EN.Certificate.SharedKeys.v26647,
       maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), mark72, mark177, template442, [
       (EN.Certificate.SharedKeys.v22736, maskMove560), (EN.Certificate.SharedKeys.v26628,
       maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), mark72, mark178, template442, [
       (EN.Certificate.SharedKeys.v22727, maskMove560), (EN.Certificate.SharedKeys.v26621,
       maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), mark72, mark179, template442, [
       (EN.Certificate.SharedKeys.v22734, maskMove560), (EN.Certificate.SharedKeys.v26634,
       maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), mark72, mark180, template442, [
       (EN.Certificate.SharedKeys.v22738, maskMove560), (EN.Certificate.SharedKeys.v26643,
       maskMove1245)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), mark72, mark181, template443, [
       (EN.Certificate.SharedKeys.v19202, maskMove572), (EN.Certificate.SharedKeys.v26122,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), mark72, mark182, template443, [
       (EN.Certificate.SharedKeys.v19216, maskMove572), (EN.Certificate.SharedKeys.v26155,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), mark72, mark183, template443, [
       (EN.Certificate.SharedKeys.v19219, maskMove572), (EN.Certificate.SharedKeys.v26157,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), mark72, mark184, template443, [
       (EN.Certificate.SharedKeys.v19213, maskMove572), (EN.Certificate.SharedKeys.v26137,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), mark72, mark185, template443, [
       (EN.Certificate.SharedKeys.v19203, maskMove573), (EN.Certificate.SharedKeys.v26113,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 186), mark72, mark186, template443, [
       (EN.Certificate.SharedKeys.v19217, maskMove572), (EN.Certificate.SharedKeys.v26143,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), mark72, mark187, template443, [
       (EN.Certificate.SharedKeys.v19220, maskMove572), (EN.Certificate.SharedKeys.v26148,
       maskMove1257)]⟩,
     ⟨(blockIndex 72), (blockIndex 188), mark72, mark188, template444, [
       (EN.Certificate.SharedKeys.v22813, maskMove575), (EN.Certificate.SharedKeys.v26670,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), mark72, mark189, template444, [
       (EN.Certificate.SharedKeys.v22830, maskMove575), (EN.Certificate.SharedKeys.v26712,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), mark72, mark190, template444, [
       (EN.Certificate.SharedKeys.v22834, maskMove575), (EN.Certificate.SharedKeys.v26713,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), mark72, mark191, template444, [
       (EN.Certificate.SharedKeys.v22833, maskMove575), (EN.Certificate.SharedKeys.v26694,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), mark72, mark192, template444, [
       (EN.Certificate.SharedKeys.v22826, maskMove575), (EN.Certificate.SharedKeys.v26687,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), mark72, mark193, template444, [
       (EN.Certificate.SharedKeys.v22814, maskMove576), (EN.Certificate.SharedKeys.v26660,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), mark72, mark194, template444, [
       (EN.Certificate.SharedKeys.v22831, maskMove575), (EN.Certificate.SharedKeys.v26700,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), mark72, mark195, template444, [
       (EN.Certificate.SharedKeys.v22835, maskMove575), (EN.Certificate.SharedKeys.v26709,
       maskMove1260)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), mark72, mark196, template445, [
       (EN.Certificate.SharedKeys.v27763, maskMove612), (EN.Certificate.SharedKeys.v27953,
       maskMove1291)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), mark72, mark197, template445, [
       (EN.Certificate.SharedKeys.v27778, maskMove612), (EN.Certificate.SharedKeys.v27956,
       maskMove1291)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), mark72, mark198, template445, [
       (EN.Certificate.SharedKeys.v27779, maskMove611), (EN.Certificate.SharedKeys.v27957,
       maskMove1291)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), mark72, mark199, template445, [
       (EN.Certificate.SharedKeys.v27775, maskMove612), (EN.Certificate.SharedKeys.v27959,
       maskMove1291)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), mark72, mark200, template445, [
       (EN.Certificate.SharedKeys.v27775, maskMove611), (EN.Certificate.SharedKeys.v27947,
       maskMove1291)]⟩,
     ⟨(blockIndex 72), (blockIndex 201), mark72, mark201, template445, [
       (EN.Certificate.SharedKeys.v27763, maskMove611), (EN.Certificate.SharedKeys.v27941,
       maskMove1292)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), mark72, mark202, template445, [
       (EN.Certificate.SharedKeys.v27770, maskMove611), (EN.Certificate.SharedKeys.v27949,
       maskMove1292)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), mark72, mark203, template446, [
       (EN.Certificate.SharedKeys.v27850, maskMove614), (EN.Certificate.SharedKeys.v28011,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), mark72, mark204, template446, [
       (EN.Certificate.SharedKeys.v27862, maskMove614), (EN.Certificate.SharedKeys.v28016,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), mark72, mark205, template446, [
       (EN.Certificate.SharedKeys.v27863, maskMove614), (EN.Certificate.SharedKeys.v28017,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), mark72, mark206, template446, [
       (EN.Certificate.SharedKeys.v27820, maskMove614), (EN.Certificate.SharedKeys.v27971,
       maskMove1294)]⟩] (by checked_rfl)

end Representatives8992

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9024


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 207), mark72, mark207, template446, [
      (EN.Certificate.SharedKeys.v27859, maskMove614), (EN.Certificate.SharedKeys.v28019,
      maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), mark72, mark208, template446, [
       (EN.Certificate.SharedKeys.v27844, maskMove614), (EN.Certificate.SharedKeys.v27998,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), mark72, mark209, template446, [
       (EN.Certificate.SharedKeys.v27829, maskMove614), (EN.Certificate.SharedKeys.v27990,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), mark72, mark210, template446, [
       (EN.Certificate.SharedKeys.v27837, maskMove614), (EN.Certificate.SharedKeys.v28005,
       maskMove1294)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), mark72, mark211, template447, [
       (EN.Certificate.SharedKeys.v27794, maskMove623), (EN.Certificate.SharedKeys.v28013,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), mark72, mark212, template447, [
       (EN.Certificate.SharedKeys.v27809, maskMove623), (EN.Certificate.SharedKeys.v28025,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), mark72, mark213, template447, [
       (EN.Certificate.SharedKeys.v27810, maskMove622), (EN.Certificate.SharedKeys.v28026,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), mark72, mark214, template447, [
       (EN.Certificate.SharedKeys.v27806, maskMove623), (EN.Certificate.SharedKeys.v28022,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), mark72, mark215, template447, [
       (EN.Certificate.SharedKeys.v27786, maskMove623), (EN.Certificate.SharedKeys.v27973,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), mark72, mark216, template447, [
       (EN.Certificate.SharedKeys.v27806, maskMove622), (EN.Certificate.SharedKeys.v28007,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), mark72, mark217, template447, [
       (EN.Certificate.SharedKeys.v27794, maskMove622), (EN.Certificate.SharedKeys.v27983,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), mark72, mark218, template447, [
       (EN.Certificate.SharedKeys.v27801, maskMove622), (EN.Certificate.SharedKeys.v28000,
       maskMove1304)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), mark72, mark219, template448, [
       (EN.Certificate.SharedKeys.v27916, maskMove625), (EN.Certificate.SharedKeys.v28062,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 220), mark72, mark220, template448, [
       (EN.Certificate.SharedKeys.v27928, maskMove625), (EN.Certificate.SharedKeys.v28065,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), mark72, mark221, template448, [
       (EN.Certificate.SharedKeys.v27929, maskMove625), (EN.Certificate.SharedKeys.v28066,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), mark72, mark222, template448, [
       (EN.Certificate.SharedKeys.v27886, maskMove625), (EN.Certificate.SharedKeys.v28038,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), mark72, mark223, template448, [
       (EN.Certificate.SharedKeys.v27925, maskMove625), (EN.Certificate.SharedKeys.v28068,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), mark72, mark224, template448, [
       (EN.Certificate.SharedKeys.v27876, maskMove625), (EN.Certificate.SharedKeys.v28040,
       maskMove1307)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), mark72, mark225, template448, [
       (EN.Certificate.SharedKeys.v27910, maskMove625), (EN.Certificate.SharedKeys.v28056,
       maskMove1306)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), mark72, mark226, template448, [
       (EN.Certificate.SharedKeys.v27895, maskMove625), (EN.Certificate.SharedKeys.v28050,
       maskMove1307)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), mark72, mark227, template448, [
       (EN.Certificate.SharedKeys.v27903, maskMove625), (EN.Certificate.SharedKeys.v28058,
       maskMove1307)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), mark73, mark73, template429, [
       (EN.Certificate.SharedKeys.v17079, maskMove269), (EN.Certificate.SharedKeys.v21951,
       maskMove922)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), mark73, mark74, template429, [
       (EN.Certificate.SharedKeys.v17072, maskMove269), (EN.Certificate.SharedKeys.v21944,
       maskMove922)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), mark73, mark75, template429, [
       (EN.Certificate.SharedKeys.v17068, maskMove270), (EN.Certificate.SharedKeys.v21938,
       maskMove923)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), mark73, mark76, template429, [
       (EN.Certificate.SharedKeys.v17078, maskMove270), (EN.Certificate.SharedKeys.v21952,
       maskMove923)]⟩,
     ⟨(blockIndex 73), (blockIndex 77), mark73, mark77, template430, [
       (EN.Certificate.SharedKeys.v18473, maskMove271), (EN.Certificate.SharedKeys.v22550,
       maskMove924)]⟩,
     ⟨(blockIndex 73), (blockIndex 78), mark73, mark78, template430, [
       (EN.Certificate.SharedKeys.v18499, maskMove271), (EN.Certificate.SharedKeys.v22563,
       maskMove924)]⟩,
     ⟨(blockIndex 73), (blockIndex 79), mark73, mark79, template430, [
       (EN.Certificate.SharedKeys.v18506, maskMove271), (EN.Certificate.SharedKeys.v22569,
       maskMove924)]⟩,
     ⟨(blockIndex 73), (blockIndex 80), mark73, mark80, template430, [
       (EN.Certificate.SharedKeys.v18503, maskMove271), (EN.Certificate.SharedKeys.v22555,
       maskMove924)]⟩,
     ⟨(blockIndex 73), (blockIndex 81), mark73, mark81, template430, [
       (EN.Certificate.SharedKeys.v18494, maskMove271), (EN.Certificate.SharedKeys.v22570,
       maskMove924)]⟩,
     ⟨(blockIndex 73), (blockIndex 82), mark73, mark82, template430, [
       (EN.Certificate.SharedKeys.v18481, maskMove271), (EN.Certificate.SharedKeys.v22558,
       maskMove925)]⟩,
     ⟨(blockIndex 73), (blockIndex 83), mark73, mark83, template430, [
       (EN.Certificate.SharedKeys.v18507, maskMove271), (EN.Certificate.SharedKeys.v22572,
       maskMove924)]⟩] (by checked_rfl)

end Representatives9024

namespace Representatives9056


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 84), mark73, mark84, template431, [
      (EN.Certificate.SharedKeys.v24633, maskMove279), (EN.Certificate.SharedKeys.v26063,
      maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 85), mark73, mark85, template431, [
       (EN.Certificate.SharedKeys.v24633, maskMove280), (EN.Certificate.SharedKeys.v26071,
       maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 86), mark73, mark86, template431, [
       (EN.Certificate.SharedKeys.v24645, maskMove279), (EN.Certificate.SharedKeys.v26078,
       maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 87), mark73, mark87, template431, [
       (EN.Certificate.SharedKeys.v24639, maskMove279), (EN.Certificate.SharedKeys.v26084,
       maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 88), mark73, mark88, template431, [
       (EN.Certificate.SharedKeys.v24646, maskMove279), (EN.Certificate.SharedKeys.v26080,
       maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 89), mark73, mark89, template431, [
       (EN.Certificate.SharedKeys.v24639, maskMove280), (EN.Certificate.SharedKeys.v26081,
       maskMove934)]⟩,
     ⟨(blockIndex 73), (blockIndex 90), mark73, mark90, template432, [
       (EN.Certificate.SharedKeys.v25643, maskMove283), (EN.Certificate.SharedKeys.v26118,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 91), mark73, mark91, template432, [
       (EN.Certificate.SharedKeys.v25649, maskMove283), (EN.Certificate.SharedKeys.v26126,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 92), mark73, mark92, template432, [
       (EN.Certificate.SharedKeys.v25655, maskMove283), (EN.Certificate.SharedKeys.v26133,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 93), mark73, mark93, template432, [
       (EN.Certificate.SharedKeys.v25649, maskMove284), (EN.Certificate.SharedKeys.v26109,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 94), mark73, mark94, template432, [
       (EN.Certificate.SharedKeys.v25656, maskMove283), (EN.Certificate.SharedKeys.v26139,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 95), mark73, mark95, template432, [
       (EN.Certificate.SharedKeys.v25658, maskMove284), (EN.Certificate.SharedKeys.v26135,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 96), mark73, mark96, template432, [
       (EN.Certificate.SharedKeys.v25657, maskMove283), (EN.Certificate.SharedKeys.v26136,
       maskMove936)]⟩,
     ⟨(blockIndex 73), (blockIndex 97), mark73, mark97, template433, [
       (EN.Certificate.SharedKeys.v24763, maskMove292), (EN.Certificate.SharedKeys.v26599,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 98), mark73, mark98, template433, [
       (EN.Certificate.SharedKeys.v24789, maskMove292), (EN.Certificate.SharedKeys.v26608,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 99), mark73, mark99, template433, [
       (EN.Certificate.SharedKeys.v24798, maskMove292), (EN.Certificate.SharedKeys.v26616,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 100), mark73, mark100, template433, [
       (EN.Certificate.SharedKeys.v24778, maskMove292), (EN.Certificate.SharedKeys.v26622,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 101), mark73, mark101, template433, [
       (EN.Certificate.SharedKeys.v24771, maskMove292), (EN.Certificate.SharedKeys.v26617,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 102), mark73, mark102, template433, [
       (EN.Certificate.SharedKeys.v24799, maskMove292), (EN.Certificate.SharedKeys.v26620,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 103), mark73, mark103, template433, [
       (EN.Certificate.SharedKeys.v24793, maskMove292), (EN.Certificate.SharedKeys.v26619,
       maskMove946)]⟩,
     ⟨(blockIndex 73), (blockIndex 104), mark73, mark104, template434, [
       (EN.Certificate.SharedKeys.v25786, maskMove294), (EN.Certificate.SharedKeys.v26665,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 105), mark73, mark105, template434, [
       (EN.Certificate.SharedKeys.v25803, maskMove294), (EN.Certificate.SharedKeys.v26674,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 106), mark73, mark106, template434, [
       (EN.Certificate.SharedKeys.v25810, maskMove294), (EN.Certificate.SharedKeys.v26682,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 107), mark73, mark107, template434, [
       (EN.Certificate.SharedKeys.v25795, maskMove294), (EN.Certificate.SharedKeys.v26655,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 108), mark73, mark108, template434, [
       (EN.Certificate.SharedKeys.v25813, maskMove294), (EN.Certificate.SharedKeys.v26688,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 109), mark73, mark109, template434, [
       (EN.Certificate.SharedKeys.v25811, maskMove294), (EN.Certificate.SharedKeys.v26683,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 110), mark73, mark110, template434, [
       (EN.Certificate.SharedKeys.v25815, maskMove294), (EN.Certificate.SharedKeys.v26686,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), mark73, mark111, template434, [
       (EN.Certificate.SharedKeys.v25814, maskMove294), (EN.Certificate.SharedKeys.v26685,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), mark73, mark128, template435, [
       (EN.Certificate.SharedKeys.v18294, maskMove407), (EN.Certificate.SharedKeys.v25660,
       maskMove1039)]⟩,
     ⟨(blockIndex 73), (blockIndex 130), mark73, mark130, template435, [
       (EN.Certificate.SharedKeys.v18290, maskMove408), (EN.Certificate.SharedKeys.v25656,
       maskMove1039)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), mark73, mark131, template435, [
       (EN.Certificate.SharedKeys.v18287, maskMove407), (EN.Certificate.SharedKeys.v25651,
       maskMove1038)]⟩,
     ⟨(blockIndex 73), (blockIndex 132), mark73, mark132, template435, [
       (EN.Certificate.SharedKeys.v18293, maskMove408), (EN.Certificate.SharedKeys.v25663,
       maskMove1039)]⟩] (by checked_rfl)

end Representatives9056

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9088


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 133), mark73, mark133, template436, [
      (EN.Certificate.SharedKeys.v22233, maskMove409), (EN.Certificate.SharedKeys.v25789,
      maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 134), mark73, mark134, template436, [
       (EN.Certificate.SharedKeys.v22259, maskMove409), (EN.Certificate.SharedKeys.v25824,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), mark73, mark135, template436, [
       (EN.Certificate.SharedKeys.v22268, maskMove409), (EN.Certificate.SharedKeys.v25828,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), mark73, mark136, template436, [
       (EN.Certificate.SharedKeys.v22266, maskMove409), (EN.Certificate.SharedKeys.v25819,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), mark73, mark137, template436, [
       (EN.Certificate.SharedKeys.v22254, maskMove409), (EN.Certificate.SharedKeys.v25813,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), mark73, mark138, template436, [
       (EN.Certificate.SharedKeys.v22241, maskMove409), (EN.Certificate.SharedKeys.v25798,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 139), mark73, mark139, template436, [
       (EN.Certificate.SharedKeys.v22269, maskMove409), (EN.Certificate.SharedKeys.v25830,
       maskMove1040)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), mark73, mark140, template437, [
       (EN.Certificate.SharedKeys.v27446, maskMove421), (EN.Certificate.SharedKeys.v27759,
       maskMove1053)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), mark73, mark141, template437, [
       (EN.Certificate.SharedKeys.v27450, maskMove421), (EN.Certificate.SharedKeys.v27767,
       maskMove1053)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), mark73, mark142, template437, [
       (EN.Certificate.SharedKeys.v27456, maskMove421), (EN.Certificate.SharedKeys.v27773,
       maskMove1053)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), mark73, mark143, template437, [
       (EN.Certificate.SharedKeys.v27460, maskMove421), (EN.Certificate.SharedKeys.v27777,
       maskMove1053)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), mark73, mark144, template437, [
       (EN.Certificate.SharedKeys.v27457, maskMove421), (EN.Certificate.SharedKeys.v27769,
       maskMove1054)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), mark73, mark145, template437, [
       (EN.Certificate.SharedKeys.v27458, maskMove421), (EN.Certificate.SharedKeys.v27774,
       maskMove1053)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), mark73, mark146, template438, [
       (EN.Certificate.SharedKeys.v27476, maskMove424), (EN.Certificate.SharedKeys.v27790,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), mark73, mark147, template438, [
       (EN.Certificate.SharedKeys.v27483, maskMove424), (EN.Certificate.SharedKeys.v27798,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), mark73, mark148, template438, [
       (EN.Certificate.SharedKeys.v27489, maskMove424), (EN.Certificate.SharedKeys.v27804,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), mark73, mark149, template438, [
       (EN.Certificate.SharedKeys.v27468, maskMove424), (EN.Certificate.SharedKeys.v27785,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), mark73, mark150, template438, [
       (EN.Certificate.SharedKeys.v27494, maskMove424), (EN.Certificate.SharedKeys.v27808,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template438, [
       (EN.Certificate.SharedKeys.v27490, maskMove424), (EN.Certificate.SharedKeys.v27800,
       maskMove1057)]⟩,
     ⟨(blockIndex 73), (blockIndex 152), mark73, mark152, template438, [
       (EN.Certificate.SharedKeys.v27491, maskMove424), (EN.Certificate.SharedKeys.v27805,
       maskMove1056)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), mark73, mark153, template439, [
       (EN.Certificate.SharedKeys.v27481, maskMove432), (EN.Certificate.SharedKeys.v27849,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), mark73, mark154, template439, [
       (EN.Certificate.SharedKeys.v27506, maskMove432), (EN.Certificate.SharedKeys.v27854,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), mark73, mark155, template439, [
       (EN.Certificate.SharedKeys.v27509, maskMove432), (EN.Certificate.SharedKeys.v27858,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template439, [
       (EN.Certificate.SharedKeys.v27494, maskMove432), (EN.Certificate.SharedKeys.v27860,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), mark73, mark157, template439, [
       (EN.Certificate.SharedKeys.v27473, maskMove432), (EN.Certificate.SharedKeys.v27819,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), mark73, mark158, template439, [
       (EN.Certificate.SharedKeys.v27503, maskMove432), (EN.Certificate.SharedKeys.v27836,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 159), mark73, mark159, template439, [
       (EN.Certificate.SharedKeys.v27499, maskMove432), (EN.Certificate.SharedKeys.v27843,
       maskMove1065)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), mark73, mark160, template440, [
       (EN.Certificate.SharedKeys.v27746, maskMove434), (EN.Certificate.SharedKeys.v27915,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), mark73, mark161, template440, [
       (EN.Certificate.SharedKeys.v27749, maskMove434), (EN.Certificate.SharedKeys.v27920,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 162), mark73, mark162, template440, [
       (EN.Certificate.SharedKeys.v27753, maskMove434), (EN.Certificate.SharedKeys.v27924,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), mark73, mark163, template440, [
       (EN.Certificate.SharedKeys.v27732, maskMove434), (EN.Certificate.SharedKeys.v27875,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), mark73, mark164, template440, [
       (EN.Certificate.SharedKeys.v27754, maskMove434), (EN.Certificate.SharedKeys.v27926,
       maskMove1068)]⟩] (by checked_rfl)

end Representatives9088

namespace Representatives9120


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 165), mark73, mark165, template440, [
      (EN.Certificate.SharedKeys.v27734, maskMove435), (EN.Certificate.SharedKeys.v27885,
      maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 166), mark73, mark166, template440, [
       (EN.Certificate.SharedKeys.v27740, maskMove434), (EN.Certificate.SharedKeys.v27902,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), mark73, mark167, template440, [
       (EN.Certificate.SharedKeys.v27742, maskMove435), (EN.Certificate.SharedKeys.v27909,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), mark73, mark168, template441, [
       (EN.Certificate.SharedKeys.v19023, maskMove558), (EN.Certificate.SharedKeys.v26069,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 169), mark73, mark169, template441, [
       (EN.Certificate.SharedKeys.v19041, maskMove558), (EN.Certificate.SharedKeys.v26102,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 170), mark73, mark170, template441, [
       (EN.Certificate.SharedKeys.v19050, maskMove558), (EN.Certificate.SharedKeys.v26105,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 171), mark73, mark171, template441, [
       (EN.Certificate.SharedKeys.v19036, maskMove558), (EN.Certificate.SharedKeys.v26084,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), mark73, mark172, template441, [
       (EN.Certificate.SharedKeys.v19045, maskMove558), (EN.Certificate.SharedKeys.v26090,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), mark73, mark173, template441, [
       (EN.Certificate.SharedKeys.v19051, maskMove558), (EN.Certificate.SharedKeys.v26095,
       maskMove1243)]⟩,
     ⟨(blockIndex 73), (blockIndex 174), mark73, mark174, template442, [
       (EN.Certificate.SharedKeys.v22716, maskMove560), (EN.Certificate.SharedKeys.v26605,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 175), mark73, mark175, template442, [
       (EN.Certificate.SharedKeys.v22737, maskMove560), (EN.Certificate.SharedKeys.v26647,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), mark73, mark176, template442, [
       (EN.Certificate.SharedKeys.v22751, maskMove560), (EN.Certificate.SharedKeys.v26649,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), mark73, mark177, template442, [
       (EN.Certificate.SharedKeys.v22749, maskMove560), (EN.Certificate.SharedKeys.v26629,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), mark73, mark178, template442, [
       (EN.Certificate.SharedKeys.v22731, maskMove560), (EN.Certificate.SharedKeys.v26622,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), mark73, mark179, template442, [
       (EN.Certificate.SharedKeys.v22742, maskMove560), (EN.Certificate.SharedKeys.v26635,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), mark73, mark180, template442, [
       (EN.Certificate.SharedKeys.v22752, maskMove560), (EN.Certificate.SharedKeys.v26644,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), mark73, mark181, template443, [
       (EN.Certificate.SharedKeys.v19205, maskMove572), (EN.Certificate.SharedKeys.v26124,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), mark73, mark182, template443, [
       (EN.Certificate.SharedKeys.v19219, maskMove572), (EN.Certificate.SharedKeys.v26157,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), mark73, mark183, template443, [
       (EN.Certificate.SharedKeys.v19223, maskMove572), (EN.Certificate.SharedKeys.v26160,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 184), mark73, mark184, template443, [
       (EN.Certificate.SharedKeys.v19215, maskMove572), (EN.Certificate.SharedKeys.v26139,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), mark73, mark185, template443, [
       (EN.Certificate.SharedKeys.v19206, maskMove573), (EN.Certificate.SharedKeys.v26115,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), mark73, mark186, template443, [
       (EN.Certificate.SharedKeys.v19220, maskMove573), (EN.Certificate.SharedKeys.v26145,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), mark73, mark187, template443, [
       (EN.Certificate.SharedKeys.v19224, maskMove572), (EN.Certificate.SharedKeys.v26150,
       maskMove1257)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), mark73, mark188, template444, [
       (EN.Certificate.SharedKeys.v22817, maskMove575), (EN.Certificate.SharedKeys.v26671,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), mark73, mark189, template444, [
       (EN.Certificate.SharedKeys.v22834, maskMove575), (EN.Certificate.SharedKeys.v26713,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), mark73, mark190, template444, [
       (EN.Certificate.SharedKeys.v22841, maskMove575), (EN.Certificate.SharedKeys.v26715,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 191), mark73, mark191, template444, [
       (EN.Certificate.SharedKeys.v22840, maskMove575), (EN.Certificate.SharedKeys.v26695,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), mark73, mark192, template444, [
       (EN.Certificate.SharedKeys.v22829, maskMove575), (EN.Certificate.SharedKeys.v26688,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), mark73, mark193, template444, [
       (EN.Certificate.SharedKeys.v22818, maskMove576), (EN.Certificate.SharedKeys.v26661,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 194), mark73, mark194, template444, [
       (EN.Certificate.SharedKeys.v22835, maskMove576), (EN.Certificate.SharedKeys.v26701,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 195), mark73, mark195, template444, [
       (EN.Certificate.SharedKeys.v22842, maskMove575), (EN.Certificate.SharedKeys.v26710,
       maskMove1260)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), mark73, mark196, template445, [
       (EN.Certificate.SharedKeys.v27765, maskMove612), (EN.Certificate.SharedKeys.v27954,
       maskMove1291)]⟩] (by checked_rfl)

end Representatives9120

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9152


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 197), mark73, mark197, template445, [
      (EN.Certificate.SharedKeys.v27779, maskMove611), (EN.Certificate.SharedKeys.v27957,
      maskMove1291)]⟩,
     ⟨(blockIndex 73), (blockIndex 198), mark73, mark198, template445, [
       (EN.Certificate.SharedKeys.v27780, maskMove611), (EN.Certificate.SharedKeys.v27961,
       maskMove1291)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), mark73, mark199, template445, [
       (EN.Certificate.SharedKeys.v27777, maskMove612), (EN.Certificate.SharedKeys.v27962,
       maskMove1291)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), mark73, mark200, template445, [
       (EN.Certificate.SharedKeys.v27776, maskMove611), (EN.Certificate.SharedKeys.v27948,
       maskMove1291)]⟩,
     ⟨(blockIndex 73), (blockIndex 201), mark73, mark201, template445, [
       (EN.Certificate.SharedKeys.v27764, maskMove611), (EN.Certificate.SharedKeys.v27942,
       maskMove1292)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), mark73, mark202, template445, [
       (EN.Certificate.SharedKeys.v27771, maskMove611), (EN.Certificate.SharedKeys.v27950,
       maskMove1292)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), mark73, mark203, template446, [
       (EN.Certificate.SharedKeys.v27851, maskMove614), (EN.Certificate.SharedKeys.v28012,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), mark73, mark204, template446, [
       (EN.Certificate.SharedKeys.v27863, maskMove614), (EN.Certificate.SharedKeys.v28017,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 205), mark73, mark205, template446, [
       (EN.Certificate.SharedKeys.v27865, maskMove614), (EN.Certificate.SharedKeys.v28021,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), mark73, mark206, template446, [
       (EN.Certificate.SharedKeys.v27821, maskMove614), (EN.Certificate.SharedKeys.v27972,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), mark73, mark207, template446, [
       (EN.Certificate.SharedKeys.v27860, maskMove614), (EN.Certificate.SharedKeys.v28023,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), mark73, mark208, template446, [
       (EN.Certificate.SharedKeys.v27845, maskMove614), (EN.Certificate.SharedKeys.v27999,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), mark73, mark209, template446, [
       (EN.Certificate.SharedKeys.v27830, maskMove614), (EN.Certificate.SharedKeys.v27991,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), mark73, mark210, template446, [
       (EN.Certificate.SharedKeys.v27838, maskMove614), (EN.Certificate.SharedKeys.v28006,
       maskMove1294)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), mark73, mark211, template447, [
       (EN.Certificate.SharedKeys.v27796, maskMove623), (EN.Certificate.SharedKeys.v28014,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), mark73, mark212, template447, [
       (EN.Certificate.SharedKeys.v27810, maskMove622), (EN.Certificate.SharedKeys.v28026,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), mark73, mark213, template447, [
       (EN.Certificate.SharedKeys.v27811, maskMove622), (EN.Certificate.SharedKeys.v28028,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), mark73, mark214, template447, [
       (EN.Certificate.SharedKeys.v27808, maskMove623), (EN.Certificate.SharedKeys.v28023,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 215), mark73, mark215, template447, [
       (EN.Certificate.SharedKeys.v27787, maskMove622), (EN.Certificate.SharedKeys.v27974,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 216), mark73, mark216, template447, [
       (EN.Certificate.SharedKeys.v27807, maskMove622), (EN.Certificate.SharedKeys.v28008,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 217), mark73, mark217, template447, [
       (EN.Certificate.SharedKeys.v27795, maskMove622), (EN.Certificate.SharedKeys.v27984,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), mark73, mark218, template447, [
       (EN.Certificate.SharedKeys.v27802, maskMove622), (EN.Certificate.SharedKeys.v28001,
       maskMove1304)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), mark73, mark219, template448, [
       (EN.Certificate.SharedKeys.v27917, maskMove625), (EN.Certificate.SharedKeys.v28063,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), mark73, mark220, template448, [
       (EN.Certificate.SharedKeys.v27929, maskMove625), (EN.Certificate.SharedKeys.v28066,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), mark73, mark221, template448, [
       (EN.Certificate.SharedKeys.v27931, maskMove625), (EN.Certificate.SharedKeys.v28070,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), mark73, mark222, template448, [
       (EN.Certificate.SharedKeys.v27887, maskMove625), (EN.Certificate.SharedKeys.v28039,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 223), mark73, mark223, template448, [
       (EN.Certificate.SharedKeys.v27926, maskMove625), (EN.Certificate.SharedKeys.v28071,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 224), mark73, mark224, template448, [
       (EN.Certificate.SharedKeys.v27877, maskMove625), (EN.Certificate.SharedKeys.v28041,
       maskMove1307)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), mark73, mark225, template448, [
       (EN.Certificate.SharedKeys.v27911, maskMove625), (EN.Certificate.SharedKeys.v28057,
       maskMove1306)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), mark73, mark226, template448, [
       (EN.Certificate.SharedKeys.v27896, maskMove625), (EN.Certificate.SharedKeys.v28051,
       maskMove1307)]⟩,
     ⟨(blockIndex 73), (blockIndex 227), mark73, mark227, template448, [
       (EN.Certificate.SharedKeys.v27904, maskMove625), (EN.Certificate.SharedKeys.v28059,
       maskMove1307)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template429, [
       (EN.Certificate.SharedKeys.v17069, maskMove269), (EN.Certificate.SharedKeys.v21942,
       maskMove922)]⟩] (by checked_rfl)

end Representatives9152

namespace Representatives9184


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template429, [
      (EN.Certificate.SharedKeys.v17064, maskMove270), (EN.Certificate.SharedKeys.v21936,
      maskMove923)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template429, [
       (EN.Certificate.SharedKeys.v17071, maskMove270), (EN.Certificate.SharedKeys.v21945,
       maskMove923)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template430, [
       (EN.Certificate.SharedKeys.v18470, maskMove271), (EN.Certificate.SharedKeys.v22550,
       maskMove925)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), mark74, mark78, template430, [
       (EN.Certificate.SharedKeys.v18492, maskMove271), (EN.Certificate.SharedKeys.v22565,
       maskMove924)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), mark74, mark79, template430, [
       (EN.Certificate.SharedKeys.v18494, maskMove271), (EN.Certificate.SharedKeys.v22570,
       maskMove924)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), mark74, mark80, template430, [
       (EN.Certificate.SharedKeys.v18493, maskMove271), (EN.Certificate.SharedKeys.v22558,
       maskMove924)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), mark74, mark81, template430, [
       (EN.Certificate.SharedKeys.v18491, maskMove271), (EN.Certificate.SharedKeys.v22569,
       maskMove925)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), mark74, mark82, template430, [
       (EN.Certificate.SharedKeys.v18478, maskMove271), (EN.Certificate.SharedKeys.v22555,
       maskMove925)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), mark74, mark83, template430, [
       (EN.Certificate.SharedKeys.v18495, maskMove271), (EN.Certificate.SharedKeys.v22571,
       maskMove925)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), mark74, mark84, template431, [
       (EN.Certificate.SharedKeys.v24628, maskMove279), (EN.Certificate.SharedKeys.v26069,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), mark74, mark85, template431, [
       (EN.Certificate.SharedKeys.v24631, maskMove280), (EN.Certificate.SharedKeys.v26077,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), mark74, mark86, template431, [
       (EN.Certificate.SharedKeys.v24639, maskMove279), (EN.Certificate.SharedKeys.v26084,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), mark74, mark87, template431, [
       (EN.Certificate.SharedKeys.v24635, maskMove279), (EN.Certificate.SharedKeys.v26105,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), mark74, mark88, template431, [
       (EN.Certificate.SharedKeys.v24640, maskMove279), (EN.Certificate.SharedKeys.v26095,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), mark74, mark89, template431, [
       (EN.Certificate.SharedKeys.v24637, maskMove279), (EN.Certificate.SharedKeys.v26099,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), mark74, mark90, template432, [
       (EN.Certificate.SharedKeys.v25644, maskMove283), (EN.Certificate.SharedKeys.v26124,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), mark74, mark91, template432, [
       (EN.Certificate.SharedKeys.v25650, maskMove283), (EN.Certificate.SharedKeys.v26132,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), mark74, mark92, template432, [
       (EN.Certificate.SharedKeys.v25656, maskMove283), (EN.Certificate.SharedKeys.v26139,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), mark74, mark93, template432, [
       (EN.Certificate.SharedKeys.v25651, maskMove284), (EN.Certificate.SharedKeys.v26115,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), mark74, mark94, template432, [
       (EN.Certificate.SharedKeys.v25659, maskMove283), (EN.Certificate.SharedKeys.v26160,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), mark74, mark95, template432, [
       (EN.Certificate.SharedKeys.v25663, maskMove283), (EN.Certificate.SharedKeys.v26150,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), mark74, mark96, template432, [
       (EN.Certificate.SharedKeys.v25661, maskMove283), (EN.Certificate.SharedKeys.v26154,
       maskMove936)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), mark74, mark97, template433, [
       (EN.Certificate.SharedKeys.v24758, maskMove292), (EN.Certificate.SharedKeys.v26605,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), mark74, mark98, template433, [
       (EN.Certificate.SharedKeys.v24775, maskMove292), (EN.Certificate.SharedKeys.v26614,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), mark74, mark99, template433, [
       (EN.Certificate.SharedKeys.v24778, maskMove292), (EN.Certificate.SharedKeys.v26622,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 100), mark74, mark100, template433, [
       (EN.Certificate.SharedKeys.v24773, maskMove292), (EN.Certificate.SharedKeys.v26649,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 101), mark74, mark101, template433, [
       (EN.Certificate.SharedKeys.v24766, maskMove292), (EN.Certificate.SharedKeys.v26629,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 102), mark74, mark102, template433, [
       (EN.Certificate.SharedKeys.v24779, maskMove292), (EN.Certificate.SharedKeys.v26644,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 103), mark74, mark103, template433, [
       (EN.Certificate.SharedKeys.v24776, maskMove292), (EN.Certificate.SharedKeys.v26640,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 104), mark74, mark104, template434, [
       (EN.Certificate.SharedKeys.v25789, maskMove294), (EN.Certificate.SharedKeys.v26671,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 105), mark74, mark105, template434, [
       (EN.Certificate.SharedKeys.v25806, maskMove294), (EN.Certificate.SharedKeys.v26680,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 106), mark74, mark106, template434, [
       (EN.Certificate.SharedKeys.v25813, maskMove294), (EN.Certificate.SharedKeys.v26688,
       maskMove948)]⟩] (by checked_rfl)

end Representatives9184

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9216


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 107), mark74, mark107, template434, [
      (EN.Certificate.SharedKeys.v25798, maskMove294), (EN.Certificate.SharedKeys.v26661,
      maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 108), mark74, mark108, template434, [
       (EN.Certificate.SharedKeys.v25828, maskMove294), (EN.Certificate.SharedKeys.v26715,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 109), mark74, mark109, template434, [
       (EN.Certificate.SharedKeys.v25819, maskMove294), (EN.Certificate.SharedKeys.v26695,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 110), mark74, mark110, template434, [
       (EN.Certificate.SharedKeys.v25830, maskMove294), (EN.Certificate.SharedKeys.v26710,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), mark74, mark111, template434, [
       (EN.Certificate.SharedKeys.v25829, maskMove294), (EN.Certificate.SharedKeys.v26706,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), mark74, mark130, template435, [
       (EN.Certificate.SharedKeys.v18289, maskMove407), (EN.Certificate.SharedKeys.v25655,
       maskMove1039)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), mark74, mark131, template435, [
       (EN.Certificate.SharedKeys.v18284, maskMove407), (EN.Certificate.SharedKeys.v25649,
       maskMove1038)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), mark74, mark132, template435, [
       (EN.Certificate.SharedKeys.v18291, maskMove408), (EN.Certificate.SharedKeys.v25658,
       maskMove1038)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), mark74, mark133, template436, [
       (EN.Certificate.SharedKeys.v22229, maskMove409), (EN.Certificate.SharedKeys.v25786,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), mark74, mark134, template436, [
       (EN.Certificate.SharedKeys.v22251, maskMove409), (EN.Certificate.SharedKeys.v25812,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), mark74, mark135, template436, [
       (EN.Certificate.SharedKeys.v22254, maskMove409), (EN.Certificate.SharedKeys.v25813,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), mark74, mark136, template436, [
       (EN.Certificate.SharedKeys.v22253, maskMove409), (EN.Certificate.SharedKeys.v25811,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), mark74, mark137, template436, [
       (EN.Certificate.SharedKeys.v22250, maskMove409), (EN.Certificate.SharedKeys.v25810,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), mark74, mark138, template436, [
       (EN.Certificate.SharedKeys.v22237, maskMove409), (EN.Certificate.SharedKeys.v25795,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), mark74, mark139, template436, [
       (EN.Certificate.SharedKeys.v22255, maskMove409), (EN.Certificate.SharedKeys.v25815,
       maskMove1040)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), mark74, mark140, template437, [
       (EN.Certificate.SharedKeys.v27446, maskMove422), (EN.Certificate.SharedKeys.v27765,
       maskMove1053)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), mark74, mark141, template437, [
       (EN.Certificate.SharedKeys.v27455, maskMove421), (EN.Certificate.SharedKeys.v27772,
       maskMove1053)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), mark74, mark142, template437, [
       (EN.Certificate.SharedKeys.v27460, maskMove421), (EN.Certificate.SharedKeys.v27777,
       maskMove1053)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), mark74, mark143, template437, [
       (EN.Certificate.SharedKeys.v27456, maskMove422), (EN.Certificate.SharedKeys.v27780,
       maskMove1054)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), mark74, mark144, template437, [
       (EN.Certificate.SharedKeys.v27458, maskMove422), (EN.Certificate.SharedKeys.v27771,
       maskMove1054)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), mark74, mark145, template437, [
       (EN.Certificate.SharedKeys.v27457, maskMove422), (EN.Certificate.SharedKeys.v27776,
       maskMove1054)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), mark74, mark146, template438, [
       (EN.Certificate.SharedKeys.v27481, maskMove424), (EN.Certificate.SharedKeys.v27796,
       maskMove1056)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), mark74, mark147, template438, [
       (EN.Certificate.SharedKeys.v27488, maskMove424), (EN.Certificate.SharedKeys.v27803,
       maskMove1056)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), mark74, mark148, template438, [
       (EN.Certificate.SharedKeys.v27494, maskMove424), (EN.Certificate.SharedKeys.v27808,
       maskMove1056)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), mark74, mark149, template438, [
       (EN.Certificate.SharedKeys.v27473, maskMove424), (EN.Certificate.SharedKeys.v27787,
       maskMove1057)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), mark74, mark150, template438, [
       (EN.Certificate.SharedKeys.v27509, maskMove424), (EN.Certificate.SharedKeys.v27811,
       maskMove1057)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template438, [
       (EN.Certificate.SharedKeys.v27499, maskMove424), (EN.Certificate.SharedKeys.v27802,
       maskMove1057)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), mark74, mark152, template438, [
       (EN.Certificate.SharedKeys.v27503, maskMove424), (EN.Certificate.SharedKeys.v27807,
       maskMove1057)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template439, [
       (EN.Certificate.SharedKeys.v27476, maskMove432), (EN.Certificate.SharedKeys.v27851,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template439, [
       (EN.Certificate.SharedKeys.v27492, maskMove432), (EN.Certificate.SharedKeys.v27856,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template439, [
       (EN.Certificate.SharedKeys.v27494, maskMove432), (EN.Certificate.SharedKeys.v27860,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template439, [
       (EN.Certificate.SharedKeys.v27489, maskMove432), (EN.Certificate.SharedKeys.v27865,
       maskMove1065)]⟩] (by checked_rfl)

end Representatives9216

namespace Representatives9248


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template439, [
      (EN.Certificate.SharedKeys.v27468, maskMove432), (EN.Certificate.SharedKeys.v27821,
      maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), mark74, mark158, template439, [
       (EN.Certificate.SharedKeys.v27491, maskMove432), (EN.Certificate.SharedKeys.v27838,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), mark74, mark159, template439, [
       (EN.Certificate.SharedKeys.v27490, maskMove432), (EN.Certificate.SharedKeys.v27845,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), mark74, mark160, template440, [
       (EN.Certificate.SharedKeys.v27746, maskMove435), (EN.Certificate.SharedKeys.v27917,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), mark74, mark161, template440, [
       (EN.Certificate.SharedKeys.v27751, maskMove434), (EN.Certificate.SharedKeys.v27922,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), mark74, mark162, template440, [
       (EN.Certificate.SharedKeys.v27754, maskMove434), (EN.Certificate.SharedKeys.v27926,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), mark74, mark163, template440, [
       (EN.Certificate.SharedKeys.v27734, maskMove434), (EN.Certificate.SharedKeys.v27877,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), mark74, mark164, template440, [
       (EN.Certificate.SharedKeys.v27753, maskMove435), (EN.Certificate.SharedKeys.v27931,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), mark74, mark165, template440, [
       (EN.Certificate.SharedKeys.v27732, maskMove435), (EN.Certificate.SharedKeys.v27887,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), mark74, mark166, template440, [
       (EN.Certificate.SharedKeys.v27742, maskMove434), (EN.Certificate.SharedKeys.v27904,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), mark74, mark167, template440, [
       (EN.Certificate.SharedKeys.v27740, maskMove435), (EN.Certificate.SharedKeys.v27911,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), mark74, mark168, template441, [
       (EN.Certificate.SharedKeys.v19019, maskMove558), (EN.Certificate.SharedKeys.v26063,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), mark74, mark169, template441, [
       (EN.Certificate.SharedKeys.v19033, maskMove558), (EN.Certificate.SharedKeys.v26082,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), mark74, mark170, template441, [
       (EN.Certificate.SharedKeys.v19036, maskMove558), (EN.Certificate.SharedKeys.v26084,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), mark74, mark171, template441, [
       (EN.Certificate.SharedKeys.v19032, maskMove558), (EN.Certificate.SharedKeys.v26078,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), mark74, mark172, template441, [
       (EN.Certificate.SharedKeys.v19034, maskMove558), (EN.Certificate.SharedKeys.v26079,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), mark74, mark173, template441, [
       (EN.Certificate.SharedKeys.v19037, maskMove558), (EN.Certificate.SharedKeys.v26080,
       maskMove1243)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), mark74, mark174, template442, [
       (EN.Certificate.SharedKeys.v22711, maskMove560), (EN.Certificate.SharedKeys.v26599,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), mark74, mark175, template442, [
       (EN.Certificate.SharedKeys.v22727, maskMove560), (EN.Certificate.SharedKeys.v26621,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), mark74, mark176, template442, [
       (EN.Certificate.SharedKeys.v22731, maskMove560), (EN.Certificate.SharedKeys.v26622,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), mark74, mark177, template442, [
       (EN.Certificate.SharedKeys.v22730, maskMove560), (EN.Certificate.SharedKeys.v26617,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), mark74, mark178, template442, [
       (EN.Certificate.SharedKeys.v22726, maskMove560), (EN.Certificate.SharedKeys.v26616,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), mark74, mark179, template442, [
       (EN.Certificate.SharedKeys.v22728, maskMove560), (EN.Certificate.SharedKeys.v26618,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), mark74, mark180, template442, [
       (EN.Certificate.SharedKeys.v22732, maskMove560), (EN.Certificate.SharedKeys.v26620,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), mark74, mark181, template443, [
       (EN.Certificate.SharedKeys.v19201, maskMove572), (EN.Certificate.SharedKeys.v26118,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), mark74, mark182, template443, [
       (EN.Certificate.SharedKeys.v19213, maskMove572), (EN.Certificate.SharedKeys.v26137,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), mark74, mark183, template443, [
       (EN.Certificate.SharedKeys.v19215, maskMove572), (EN.Certificate.SharedKeys.v26139,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), mark74, mark184, template443, [
       (EN.Certificate.SharedKeys.v19212, maskMove572), (EN.Certificate.SharedKeys.v26133,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), mark74, mark185, template443, [
       (EN.Certificate.SharedKeys.v19201, maskMove573), (EN.Certificate.SharedKeys.v26109,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), mark74, mark186, template443, [
       (EN.Certificate.SharedKeys.v19213, maskMove573), (EN.Certificate.SharedKeys.v26134,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), mark74, mark187, template443, [
       (EN.Certificate.SharedKeys.v19215, maskMove573), (EN.Certificate.SharedKeys.v26135,
       maskMove1257)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), mark74, mark188, template444, [
       (EN.Certificate.SharedKeys.v22812, maskMove575), (EN.Certificate.SharedKeys.v26665,
       maskMove1260)]⟩] (by checked_rfl)

end Representatives9248

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9280


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 189), mark74, mark189, template444, [
      (EN.Certificate.SharedKeys.v22826, maskMove575), (EN.Certificate.SharedKeys.v26687,
      maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), mark74, mark190, template444, [
       (EN.Certificate.SharedKeys.v22829, maskMove575), (EN.Certificate.SharedKeys.v26688,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), mark74, mark191, template444, [
       (EN.Certificate.SharedKeys.v22828, maskMove575), (EN.Certificate.SharedKeys.v26683,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), mark74, mark192, template444, [
       (EN.Certificate.SharedKeys.v22825, maskMove575), (EN.Certificate.SharedKeys.v26682,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), mark74, mark193, template444, [
       (EN.Certificate.SharedKeys.v22812, maskMove576), (EN.Certificate.SharedKeys.v26655,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), mark74, mark194, template444, [
       (EN.Certificate.SharedKeys.v22826, maskMove576), (EN.Certificate.SharedKeys.v26684,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), mark74, mark195, template444, [
       (EN.Certificate.SharedKeys.v22829, maskMove576), (EN.Certificate.SharedKeys.v26686,
       maskMove1260)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), mark74, mark196, template445, [
       (EN.Certificate.SharedKeys.v27759, maskMove612), (EN.Certificate.SharedKeys.v27954,
       maskMove1292)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), mark74, mark197, template445, [
       (EN.Certificate.SharedKeys.v27775, maskMove612), (EN.Certificate.SharedKeys.v27959,
       maskMove1291)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), mark74, mark198, template445, [
       (EN.Certificate.SharedKeys.v27777, maskMove612), (EN.Certificate.SharedKeys.v27962,
       maskMove1291)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), mark74, mark199, template445, [
       (EN.Certificate.SharedKeys.v27773, maskMove612), (EN.Certificate.SharedKeys.v27961,
       maskMove1292)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), mark74, mark200, template445, [
       (EN.Certificate.SharedKeys.v27774, maskMove612), (EN.Certificate.SharedKeys.v27950,
       maskMove1291)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), mark74, mark201, template445, [
       (EN.Certificate.SharedKeys.v27762, maskMove611), (EN.Certificate.SharedKeys.v27940,
       maskMove1292)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), mark74, mark202, template445, [
       (EN.Certificate.SharedKeys.v27769, maskMove611), (EN.Certificate.SharedKeys.v27948,
       maskMove1292)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), mark74, mark203, template446, [
       (EN.Certificate.SharedKeys.v27849, maskMove614), (EN.Certificate.SharedKeys.v28014,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), mark74, mark204, template446, [
       (EN.Certificate.SharedKeys.v27859, maskMove614), (EN.Certificate.SharedKeys.v28019,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), mark74, mark205, template446, [
       (EN.Certificate.SharedKeys.v27860, maskMove614), (EN.Certificate.SharedKeys.v28023,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), mark74, mark206, template446, [
       (EN.Certificate.SharedKeys.v27819, maskMove614), (EN.Certificate.SharedKeys.v27974,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), mark74, mark207, template446, [
       (EN.Certificate.SharedKeys.v27858, maskMove614), (EN.Certificate.SharedKeys.v28028,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), mark74, mark208, template446, [
       (EN.Certificate.SharedKeys.v27843, maskMove614), (EN.Certificate.SharedKeys.v28001,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), mark74, mark209, template446, [
       (EN.Certificate.SharedKeys.v27828, maskMove614), (EN.Certificate.SharedKeys.v27993,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), mark74, mark210, template446, [
       (EN.Certificate.SharedKeys.v27836, maskMove614), (EN.Certificate.SharedKeys.v28008,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), mark74, mark211, template447, [
       (EN.Certificate.SharedKeys.v27790, maskMove623), (EN.Certificate.SharedKeys.v28012,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), mark74, mark212, template447, [
       (EN.Certificate.SharedKeys.v27806, maskMove623), (EN.Certificate.SharedKeys.v28022,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), mark74, mark213, template447, [
       (EN.Certificate.SharedKeys.v27808, maskMove623), (EN.Certificate.SharedKeys.v28023,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), mark74, mark214, template447, [
       (EN.Certificate.SharedKeys.v27804, maskMove623), (EN.Certificate.SharedKeys.v28021,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), mark74, mark215, template447, [
       (EN.Certificate.SharedKeys.v27785, maskMove623), (EN.Certificate.SharedKeys.v27972,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), mark74, mark216, template447, [
       (EN.Certificate.SharedKeys.v27805, maskMove623), (EN.Certificate.SharedKeys.v28006,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), mark74, mark217, template447, [
       (EN.Certificate.SharedKeys.v27793, maskMove622), (EN.Certificate.SharedKeys.v27982,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), mark74, mark218, template447, [
       (EN.Certificate.SharedKeys.v27800, maskMove622), (EN.Certificate.SharedKeys.v27999,
       maskMove1304)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), mark74, mark219, template448, [
       (EN.Certificate.SharedKeys.v27915, maskMove625), (EN.Certificate.SharedKeys.v28063,
       maskMove1307)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), mark74, mark220, template448, [
       (EN.Certificate.SharedKeys.v27925, maskMove625), (EN.Certificate.SharedKeys.v28068,
       maskMove1306)]⟩] (by checked_rfl)

end Representatives9280

namespace Representatives9312


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 221), mark74, mark221, template448, [
      (EN.Certificate.SharedKeys.v27926, maskMove625), (EN.Certificate.SharedKeys.v28071,
      maskMove1306)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), mark74, mark222, template448, [
       (EN.Certificate.SharedKeys.v27885, maskMove625), (EN.Certificate.SharedKeys.v28041,
       maskMove1306)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), mark74, mark223, template448, [
       (EN.Certificate.SharedKeys.v27924, maskMove625), (EN.Certificate.SharedKeys.v28070,
       maskMove1307)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), mark74, mark224, template448, [
       (EN.Certificate.SharedKeys.v27875, maskMove625), (EN.Certificate.SharedKeys.v28039,
       maskMove1307)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), mark74, mark225, template448, [
       (EN.Certificate.SharedKeys.v27909, maskMove625), (EN.Certificate.SharedKeys.v28059,
       maskMove1306)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), mark74, mark226, template448, [
       (EN.Certificate.SharedKeys.v27894, maskMove625), (EN.Certificate.SharedKeys.v28049,
       maskMove1307)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), mark74, mark227, template448, [
       (EN.Certificate.SharedKeys.v27902, maskMove625), (EN.Certificate.SharedKeys.v28057,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template429, [
       (EN.Certificate.SharedKeys.v17063, maskMove269), (EN.Certificate.SharedKeys.v21935,
       maskMove922)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), mark75, mark76, template429, [
       (EN.Certificate.SharedKeys.v17067, maskMove269), (EN.Certificate.SharedKeys.v21940,
       maskMove922)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template430, [
       (EN.Certificate.SharedKeys.v18469, maskMove271), (EN.Certificate.SharedKeys.v22549,
       maskMove925)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), mark75, mark78, template430, [
       (EN.Certificate.SharedKeys.v18486, maskMove271), (EN.Certificate.SharedKeys.v22564,
       maskMove924)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), mark75, mark79, template430, [
       (EN.Certificate.SharedKeys.v18488, maskMove271), (EN.Certificate.SharedKeys.v22565,
       maskMove925)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), mark75, mark80, template430, [
       (EN.Certificate.SharedKeys.v18487, maskMove271), (EN.Certificate.SharedKeys.v22557,
       maskMove924)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), mark75, mark81, template430, [
       (EN.Certificate.SharedKeys.v18485, maskMove271), (EN.Certificate.SharedKeys.v22563,
       maskMove925)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), mark75, mark82, template430, [
       (EN.Certificate.SharedKeys.v18477, maskMove271), (EN.Certificate.SharedKeys.v22554,
       maskMove925)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), mark75, mark83, template430, [
       (EN.Certificate.SharedKeys.v18489, maskMove271), (EN.Certificate.SharedKeys.v22566,
       maskMove925)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), mark75, mark84, template431, [
       (EN.Certificate.SharedKeys.v24629, maskMove279), (EN.Certificate.SharedKeys.v26067,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), mark75, mark85, template431, [
       (EN.Certificate.SharedKeys.v24632, maskMove280), (EN.Certificate.SharedKeys.v26075,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), mark75, mark86, template431, [
       (EN.Certificate.SharedKeys.v24643, maskMove279), (EN.Certificate.SharedKeys.v26082,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), mark75, mark87, template431, [
       (EN.Certificate.SharedKeys.v24636, maskMove279), (EN.Certificate.SharedKeys.v26102,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), mark75, mark88, template431, [
       (EN.Certificate.SharedKeys.v24644, maskMove279), (EN.Certificate.SharedKeys.v26093,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), mark75, mark89, template431, [
       (EN.Certificate.SharedKeys.v24638, maskMove280), (EN.Certificate.SharedKeys.v26097,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), mark75, mark90, template432, [
       (EN.Certificate.SharedKeys.v25644, maskMove284), (EN.Certificate.SharedKeys.v26122,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), mark75, mark91, template432, [
       (EN.Certificate.SharedKeys.v25651, maskMove283), (EN.Certificate.SharedKeys.v26130,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), mark75, mark92, template432, [
       (EN.Certificate.SharedKeys.v25656, maskMove284), (EN.Certificate.SharedKeys.v26137,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), mark75, mark93, template432, [
       (EN.Certificate.SharedKeys.v25650, maskMove284), (EN.Certificate.SharedKeys.v26113,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 94), mark75, mark94, template432, [
       (EN.Certificate.SharedKeys.v25660, maskMove283), (EN.Certificate.SharedKeys.v26157,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), mark75, mark95, template432, [
       (EN.Certificate.SharedKeys.v25662, maskMove284), (EN.Certificate.SharedKeys.v26148,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), mark75, mark96, template432, [
       (EN.Certificate.SharedKeys.v25661, maskMove284), (EN.Certificate.SharedKeys.v26152,
       maskMove936)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), mark75, mark97, template433, [
       (EN.Certificate.SharedKeys.v24759, maskMove292), (EN.Certificate.SharedKeys.v26604,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 98), mark75, mark98, template433, [
       (EN.Certificate.SharedKeys.v24781, maskMove292), (EN.Certificate.SharedKeys.v26613,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), mark75, mark99, template433, [
       (EN.Certificate.SharedKeys.v24784, maskMove292), (EN.Certificate.SharedKeys.v26621,
       maskMove946)]⟩] (by checked_rfl)

end Representatives9312

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9344


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 100), mark75, mark100, template433, [
      (EN.Certificate.SharedKeys.v24774, maskMove292), (EN.Certificate.SharedKeys.v26647,
      maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 101), mark75, mark101, template433, [
       (EN.Certificate.SharedKeys.v24767, maskMove292), (EN.Certificate.SharedKeys.v26628,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 102), mark75, mark102, template433, [
       (EN.Certificate.SharedKeys.v24785, maskMove292), (EN.Certificate.SharedKeys.v26643,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 103), mark75, mark103, template433, [
       (EN.Certificate.SharedKeys.v24782, maskMove292), (EN.Certificate.SharedKeys.v26639,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 104), mark75, mark104, template434, [
       (EN.Certificate.SharedKeys.v25788, maskMove294), (EN.Certificate.SharedKeys.v26670,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 105), mark75, mark105, template434, [
       (EN.Certificate.SharedKeys.v25805, maskMove294), (EN.Certificate.SharedKeys.v26679,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 106), mark75, mark106, template434, [
       (EN.Certificate.SharedKeys.v25812, maskMove294), (EN.Certificate.SharedKeys.v26687,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 107), mark75, mark107, template434, [
       (EN.Certificate.SharedKeys.v25797, maskMove294), (EN.Certificate.SharedKeys.v26660,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 108), mark75, mark108, template434, [
       (EN.Certificate.SharedKeys.v25824, maskMove294), (EN.Certificate.SharedKeys.v26713,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 109), mark75, mark109, template434, [
       (EN.Certificate.SharedKeys.v25818, maskMove294), (EN.Certificate.SharedKeys.v26694,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 110), mark75, mark110, template434, [
       (EN.Certificate.SharedKeys.v25826, maskMove294), (EN.Certificate.SharedKeys.v26709,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 111), mark75, mark111, template434, [
       (EN.Certificate.SharedKeys.v25825, maskMove294), (EN.Certificate.SharedKeys.v26705,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), mark75, mark131, template435, [
       (EN.Certificate.SharedKeys.v18283, maskMove407), (EN.Certificate.SharedKeys.v25648,
       maskMove1039)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), mark75, mark132, template435, [
       (EN.Certificate.SharedKeys.v18286, maskMove408), (EN.Certificate.SharedKeys.v25654,
       maskMove1039)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), mark75, mark133, template436, [
       (EN.Certificate.SharedKeys.v22228, maskMove409), (EN.Certificate.SharedKeys.v25785,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), mark75, mark134, template436, [
       (EN.Certificate.SharedKeys.v22245, maskMove409), (EN.Certificate.SharedKeys.v25805,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), mark75, mark135, template436, [
       (EN.Certificate.SharedKeys.v22248, maskMove409), (EN.Certificate.SharedKeys.v25806,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), mark75, mark136, template436, [
       (EN.Certificate.SharedKeys.v22247, maskMove409), (EN.Certificate.SharedKeys.v25804,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template436, [
       (EN.Certificate.SharedKeys.v22244, maskMove409), (EN.Certificate.SharedKeys.v25803,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), mark75, mark138, template436, [
       (EN.Certificate.SharedKeys.v22236, maskMove409), (EN.Certificate.SharedKeys.v25794,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template436, [
       (EN.Certificate.SharedKeys.v22249, maskMove409), (EN.Certificate.SharedKeys.v25808,
       maskMove1040)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template437, [
       (EN.Certificate.SharedKeys.v27445, maskMove422), (EN.Certificate.SharedKeys.v27763,
       maskMove1053)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template437, [
       (EN.Certificate.SharedKeys.v27453, maskMove421), (EN.Certificate.SharedKeys.v27770,
       maskMove1053)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template437, [
       (EN.Certificate.SharedKeys.v27455, maskMove422), (EN.Certificate.SharedKeys.v27775,
       maskMove1053)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template437, [
       (EN.Certificate.SharedKeys.v27450, maskMove422), (EN.Certificate.SharedKeys.v27779,
       maskMove1054)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template437, [
       (EN.Certificate.SharedKeys.v27452, maskMove422), (EN.Certificate.SharedKeys.v27770,
       maskMove1054)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template437, [
       (EN.Certificate.SharedKeys.v27451, maskMove422), (EN.Certificate.SharedKeys.v27775,
       maskMove1054)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template438, [
       (EN.Certificate.SharedKeys.v27479, maskMove424), (EN.Certificate.SharedKeys.v27794,
       maskMove1056)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template438, [
       (EN.Certificate.SharedKeys.v27486, maskMove424), (EN.Certificate.SharedKeys.v27801,
       maskMove1056)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template438, [
       (EN.Certificate.SharedKeys.v27492, maskMove424), (EN.Certificate.SharedKeys.v27806,
       maskMove1056)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template438, [
       (EN.Certificate.SharedKeys.v27471, maskMove424), (EN.Certificate.SharedKeys.v27786,
       maskMove1056)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template438, [
       (EN.Certificate.SharedKeys.v27506, maskMove424), (EN.Certificate.SharedKeys.v27810,
       maskMove1057)]⟩] (by checked_rfl)

end Representatives9344

namespace Representatives9376


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template438, [
      (EN.Certificate.SharedKeys.v27497, maskMove424), (EN.Certificate.SharedKeys.v27801,
      maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template438, [
       (EN.Certificate.SharedKeys.v27501, maskMove424), (EN.Certificate.SharedKeys.v27806,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template439, [
       (EN.Certificate.SharedKeys.v27475, maskMove432), (EN.Certificate.SharedKeys.v27850,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template439, [
       (EN.Certificate.SharedKeys.v27486, maskMove432), (EN.Certificate.SharedKeys.v27855,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template439, [
       (EN.Certificate.SharedKeys.v27488, maskMove432), (EN.Certificate.SharedKeys.v27859,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template439, [
       (EN.Certificate.SharedKeys.v27483, maskMove432), (EN.Certificate.SharedKeys.v27863,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template439, [
       (EN.Certificate.SharedKeys.v27467, maskMove432), (EN.Certificate.SharedKeys.v27820,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), mark75, mark158, template439, [
       (EN.Certificate.SharedKeys.v27485, maskMove432), (EN.Certificate.SharedKeys.v27837,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), mark75, mark159, template439, [
       (EN.Certificate.SharedKeys.v27484, maskMove432), (EN.Certificate.SharedKeys.v27844,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), mark75, mark160, template440, [
       (EN.Certificate.SharedKeys.v27745, maskMove435), (EN.Certificate.SharedKeys.v27916,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), mark75, mark161, template440, [
       (EN.Certificate.SharedKeys.v27750, maskMove434), (EN.Certificate.SharedKeys.v27921,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), mark75, mark162, template440, [
       (EN.Certificate.SharedKeys.v27751, maskMove435), (EN.Certificate.SharedKeys.v27925,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), mark75, mark163, template440, [
       (EN.Certificate.SharedKeys.v27733, maskMove434), (EN.Certificate.SharedKeys.v27876,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), mark75, mark164, template440, [
       (EN.Certificate.SharedKeys.v27749, maskMove435), (EN.Certificate.SharedKeys.v27929,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), mark75, mark165, template440, [
       (EN.Certificate.SharedKeys.v27731, maskMove435), (EN.Certificate.SharedKeys.v27886,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), mark75, mark166, template440, [
       (EN.Certificate.SharedKeys.v27741, maskMove434), (EN.Certificate.SharedKeys.v27903,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), mark75, mark167, template440, [
       (EN.Certificate.SharedKeys.v27739, maskMove435), (EN.Certificate.SharedKeys.v27910,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), mark75, mark168, template441, [
       (EN.Certificate.SharedKeys.v19018, maskMove558), (EN.Certificate.SharedKeys.v26062,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), mark75, mark169, template441, [
       (EN.Certificate.SharedKeys.v19027, maskMove558), (EN.Certificate.SharedKeys.v26075,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), mark75, mark170, template441, [
       (EN.Certificate.SharedKeys.v19030, maskMove558), (EN.Certificate.SharedKeys.v26077,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), mark75, mark171, template441, [
       (EN.Certificate.SharedKeys.v19026, maskMove558), (EN.Certificate.SharedKeys.v26071,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), mark75, mark172, template441, [
       (EN.Certificate.SharedKeys.v19028, maskMove558), (EN.Certificate.SharedKeys.v26072,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), mark75, mark173, template441, [
       (EN.Certificate.SharedKeys.v19031, maskMove558), (EN.Certificate.SharedKeys.v26073,
       maskMove1243)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), mark75, mark174, template442, [
       (EN.Certificate.SharedKeys.v22710, maskMove560), (EN.Certificate.SharedKeys.v26598,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), mark75, mark175, template442, [
       (EN.Certificate.SharedKeys.v22720, maskMove560), (EN.Certificate.SharedKeys.v26613,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), mark75, mark176, template442, [
       (EN.Certificate.SharedKeys.v22724, maskMove560), (EN.Certificate.SharedKeys.v26614,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), mark75, mark177, template442, [
       (EN.Certificate.SharedKeys.v22723, maskMove560), (EN.Certificate.SharedKeys.v26609,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), mark75, mark178, template442, [
       (EN.Certificate.SharedKeys.v22719, maskMove560), (EN.Certificate.SharedKeys.v26608,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), mark75, mark179, template442, [
       (EN.Certificate.SharedKeys.v22721, maskMove560), (EN.Certificate.SharedKeys.v26610,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), mark75, mark180, template442, [
       (EN.Certificate.SharedKeys.v22725, maskMove560), (EN.Certificate.SharedKeys.v26612,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), mark75, mark181, template443, [
       (EN.Certificate.SharedKeys.v19200, maskMove572), (EN.Certificate.SharedKeys.v26117,
       maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), mark75, mark182, template443, [
       (EN.Certificate.SharedKeys.v19209, maskMove572), (EN.Certificate.SharedKeys.v26130,
       maskMove1257)]⟩] (by checked_rfl)

end Representatives9376

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9408


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 75), (blockIndex 183), mark75, mark183, template443, [
      (EN.Certificate.SharedKeys.v19211, maskMove572), (EN.Certificate.SharedKeys.v26132,
      maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), mark75, mark184, template443, [
       (EN.Certificate.SharedKeys.v19208, maskMove572), (EN.Certificate.SharedKeys.v26126,
       maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), mark75, mark185, template443, [
       (EN.Certificate.SharedKeys.v19200, maskMove573), (EN.Certificate.SharedKeys.v26108,
       maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), mark75, mark186, template443, [
       (EN.Certificate.SharedKeys.v19209, maskMove573), (EN.Certificate.SharedKeys.v26127,
       maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), mark75, mark187, template443, [
       (EN.Certificate.SharedKeys.v19211, maskMove573), (EN.Certificate.SharedKeys.v26128,
       maskMove1257)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), mark75, mark188, template444, [
       (EN.Certificate.SharedKeys.v22811, maskMove575), (EN.Certificate.SharedKeys.v26664,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), mark75, mark189, template444, [
       (EN.Certificate.SharedKeys.v22821, maskMove575), (EN.Certificate.SharedKeys.v26679,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), mark75, mark190, template444, [
       (EN.Certificate.SharedKeys.v22824, maskMove575), (EN.Certificate.SharedKeys.v26680,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), mark75, mark191, template444, [
       (EN.Certificate.SharedKeys.v22823, maskMove575), (EN.Certificate.SharedKeys.v26675,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), mark75, mark192, template444, [
       (EN.Certificate.SharedKeys.v22820, maskMove575), (EN.Certificate.SharedKeys.v26674,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), mark75, mark193, template444, [
       (EN.Certificate.SharedKeys.v22811, maskMove576), (EN.Certificate.SharedKeys.v26654,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), mark75, mark194, template444, [
       (EN.Certificate.SharedKeys.v22821, maskMove576), (EN.Certificate.SharedKeys.v26676,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), mark75, mark195, template444, [
       (EN.Certificate.SharedKeys.v22824, maskMove576), (EN.Certificate.SharedKeys.v26678,
       maskMove1260)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), mark75, mark196, template445, [
       (EN.Certificate.SharedKeys.v27758, maskMove612), (EN.Certificate.SharedKeys.v27953,
       maskMove1292)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), mark75, mark197, template445, [
       (EN.Certificate.SharedKeys.v27770, maskMove612), (EN.Certificate.SharedKeys.v27958,
       maskMove1291)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), mark75, mark198, template445, [
       (EN.Certificate.SharedKeys.v27772, maskMove612), (EN.Certificate.SharedKeys.v27959,
       maskMove1292)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), mark75, mark199, template445, [
       (EN.Certificate.SharedKeys.v27767, maskMove612), (EN.Certificate.SharedKeys.v27957,
       maskMove1292)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), mark75, mark200, template445, [
       (EN.Certificate.SharedKeys.v27769, maskMove612), (EN.Certificate.SharedKeys.v27949,
       maskMove1291)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), mark75, mark201, template445, [
       (EN.Certificate.SharedKeys.v27761, maskMove611), (EN.Certificate.SharedKeys.v27939,
       maskMove1292)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), mark75, mark202, template445, [
       (EN.Certificate.SharedKeys.v27768, maskMove612), (EN.Certificate.SharedKeys.v27947,
       maskMove1292)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), mark75, mark203, template446, [
       (EN.Certificate.SharedKeys.v27848, maskMove614), (EN.Certificate.SharedKeys.v28013,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), mark75, mark204, template446, [
       (EN.Certificate.SharedKeys.v27855, maskMove614), (EN.Certificate.SharedKeys.v28018,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), mark75, mark205, template446, [
       (EN.Certificate.SharedKeys.v27856, maskMove614), (EN.Certificate.SharedKeys.v28022,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), mark75, mark206, template446, [
       (EN.Certificate.SharedKeys.v27818, maskMove614), (EN.Certificate.SharedKeys.v27973,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), mark75, mark207, template446, [
       (EN.Certificate.SharedKeys.v27854, maskMove614), (EN.Certificate.SharedKeys.v28026,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), mark75, mark208, template446, [
       (EN.Certificate.SharedKeys.v27842, maskMove614), (EN.Certificate.SharedKeys.v28000,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), mark75, mark209, template446, [
       (EN.Certificate.SharedKeys.v27827, maskMove614), (EN.Certificate.SharedKeys.v27992,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), mark75, mark210, template446, [
       (EN.Certificate.SharedKeys.v27835, maskMove614), (EN.Certificate.SharedKeys.v28007,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), mark75, mark211, template447, [
       (EN.Certificate.SharedKeys.v27789, maskMove623), (EN.Certificate.SharedKeys.v28011,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), mark75, mark212, template447, [
       (EN.Certificate.SharedKeys.v27801, maskMove623), (EN.Certificate.SharedKeys.v28018,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), mark75, mark213, template447, [
       (EN.Certificate.SharedKeys.v27803, maskMove623), (EN.Certificate.SharedKeys.v28019,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), mark75, mark214, template447, [
       (EN.Certificate.SharedKeys.v27798, maskMove623), (EN.Certificate.SharedKeys.v28017,
       maskMove1304)]⟩] (by checked_rfl)

end Representatives9408

namespace Representatives9440


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 215), mark75, mark215, template447, [
      (EN.Certificate.SharedKeys.v27784, maskMove623), (EN.Certificate.SharedKeys.v27971,
      maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), mark75, mark216, template447, [
       (EN.Certificate.SharedKeys.v27800, maskMove623), (EN.Certificate.SharedKeys.v28005,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), mark75, mark217, template447, [
       (EN.Certificate.SharedKeys.v27792, maskMove622), (EN.Certificate.SharedKeys.v27981,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), mark75, mark218, template447, [
       (EN.Certificate.SharedKeys.v27799, maskMove623), (EN.Certificate.SharedKeys.v27998,
       maskMove1304)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), mark75, mark219, template448, [
       (EN.Certificate.SharedKeys.v27914, maskMove625), (EN.Certificate.SharedKeys.v28062,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), mark75, mark220, template448, [
       (EN.Certificate.SharedKeys.v27921, maskMove625), (EN.Certificate.SharedKeys.v28067,
       maskMove1306)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), mark75, mark221, template448, [
       (EN.Certificate.SharedKeys.v27922, maskMove625), (EN.Certificate.SharedKeys.v28068,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), mark75, mark222, template448, [
       (EN.Certificate.SharedKeys.v27884, maskMove625), (EN.Certificate.SharedKeys.v28040,
       maskMove1306)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), mark75, mark223, template448, [
       (EN.Certificate.SharedKeys.v27920, maskMove625), (EN.Certificate.SharedKeys.v28066,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), mark75, mark224, template448, [
       (EN.Certificate.SharedKeys.v27874, maskMove625), (EN.Certificate.SharedKeys.v28038,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), mark75, mark225, template448, [
       (EN.Certificate.SharedKeys.v27908, maskMove625), (EN.Certificate.SharedKeys.v28058,
       maskMove1306)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), mark75, mark226, template448, [
       (EN.Certificate.SharedKeys.v27893, maskMove625), (EN.Certificate.SharedKeys.v28048,
       maskMove1307)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), mark75, mark227, template448, [
       (EN.Certificate.SharedKeys.v27901, maskMove625), (EN.Certificate.SharedKeys.v28056,
       maskMove1307)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), mark76, mark76, template429, [
       (EN.Certificate.SharedKeys.v17077, maskMove269), (EN.Certificate.SharedKeys.v21955,
       maskMove922)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), mark76, mark77, template430, [
       (EN.Certificate.SharedKeys.v18475, maskMove271), (EN.Certificate.SharedKeys.v22552,
       maskMove924)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), mark76, mark78, template430, [
       (EN.Certificate.SharedKeys.v18501, maskMove271), (EN.Certificate.SharedKeys.v22568,
       maskMove924)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), mark76, mark79, template430, [
       (EN.Certificate.SharedKeys.v18508, maskMove271), (EN.Certificate.SharedKeys.v22573,
       maskMove924)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), mark76, mark80, template430, [
       (EN.Certificate.SharedKeys.v18505, maskMove271), (EN.Certificate.SharedKeys.v22561,
       maskMove924)]⟩,
     ⟨(blockIndex 76), (blockIndex 81), mark76, mark81, template430, [
       (EN.Certificate.SharedKeys.v18496, maskMove271), (EN.Certificate.SharedKeys.v22573,
       maskMove925)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), mark76, mark82, template430, [
       (EN.Certificate.SharedKeys.v18483, maskMove271), (EN.Certificate.SharedKeys.v22561,
       maskMove925)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), mark76, mark83, template430, [
       (EN.Certificate.SharedKeys.v18510, maskMove271), (EN.Certificate.SharedKeys.v22576,
       maskMove925)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), mark76, mark84, template431, [
       (EN.Certificate.SharedKeys.v24632, maskMove279), (EN.Certificate.SharedKeys.v26068,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), mark76, mark85, template431, [
       (EN.Certificate.SharedKeys.v24629, maskMove280), (EN.Certificate.SharedKeys.v26076,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), mark76, mark86, template431, [
       (EN.Certificate.SharedKeys.v24643, maskMove280), (EN.Certificate.SharedKeys.v26083,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), mark76, mark87, template431, [
       (EN.Certificate.SharedKeys.v24638, maskMove279), (EN.Certificate.SharedKeys.v26104,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), mark76, mark88, template431, [
       (EN.Certificate.SharedKeys.v24644, maskMove280), (EN.Certificate.SharedKeys.v26094,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 89), mark76, mark89, template431, [
       (EN.Certificate.SharedKeys.v24636, maskMove280), (EN.Certificate.SharedKeys.v26098,
       maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 90), mark76, mark90, template432, [
       (EN.Certificate.SharedKeys.v25646, maskMove283), (EN.Certificate.SharedKeys.v26123,
       maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), mark76, mark91, template432, [
       (EN.Certificate.SharedKeys.v25653, maskMove283), (EN.Certificate.SharedKeys.v26131,
       maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), mark76, mark92, template432, [
       (EN.Certificate.SharedKeys.v25658, maskMove283), (EN.Certificate.SharedKeys.v26138,
       maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), mark76, mark93, template432, [
       (EN.Certificate.SharedKeys.v25654, maskMove284), (EN.Certificate.SharedKeys.v26114,
       maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 94), mark76, mark94, template432, [
       (EN.Certificate.SharedKeys.v25662, maskMove283), (EN.Certificate.SharedKeys.v26159,
       maskMove936)]⟩] (by checked_rfl)

end Representatives9440

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9472


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 95), mark76, mark95, template432, [
      (EN.Certificate.SharedKeys.v25667, maskMove283), (EN.Certificate.SharedKeys.v26149,
      maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 96), mark76, mark96, template432, [
       (EN.Certificate.SharedKeys.v25665, maskMove283), (EN.Certificate.SharedKeys.v26153,
       maskMove936)]⟩,
     ⟨(blockIndex 76), (blockIndex 97), mark76, mark97, template433, [
       (EN.Certificate.SharedKeys.v24762, maskMove292), (EN.Certificate.SharedKeys.v26606,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 98), mark76, mark98, template433, [
       (EN.Certificate.SharedKeys.v24788, maskMove292), (EN.Certificate.SharedKeys.v26615,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 99), mark76, mark99, template433, [
       (EN.Certificate.SharedKeys.v24796, maskMove292), (EN.Certificate.SharedKeys.v26623,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 100), mark76, mark100, template433, [
       (EN.Certificate.SharedKeys.v24777, maskMove292), (EN.Certificate.SharedKeys.v26650,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 101), mark76, mark101, template433, [
       (EN.Certificate.SharedKeys.v24770, maskMove292), (EN.Certificate.SharedKeys.v26630,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 102), mark76, mark102, template433, [
       (EN.Certificate.SharedKeys.v24797, maskMove292), (EN.Certificate.SharedKeys.v26645,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 103), mark76, mark103, template433, [
       (EN.Certificate.SharedKeys.v24792, maskMove292), (EN.Certificate.SharedKeys.v26641,
       maskMove946)]⟩,
     ⟨(blockIndex 76), (blockIndex 104), mark76, mark104, template434, [
       (EN.Certificate.SharedKeys.v25792, maskMove294), (EN.Certificate.SharedKeys.v26672,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 105), mark76, mark105, template434, [
       (EN.Certificate.SharedKeys.v25809, maskMove294), (EN.Certificate.SharedKeys.v26681,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 106), mark76, mark106, template434, [
       (EN.Certificate.SharedKeys.v25816, maskMove294), (EN.Certificate.SharedKeys.v26689,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 107), mark76, mark107, template434, [
       (EN.Certificate.SharedKeys.v25801, maskMove294), (EN.Certificate.SharedKeys.v26662,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 108), mark76, mark108, template434, [
       (EN.Certificate.SharedKeys.v25831, maskMove294), (EN.Certificate.SharedKeys.v26716,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 109), mark76, mark109, template434, [
       (EN.Certificate.SharedKeys.v25822, maskMove294), (EN.Certificate.SharedKeys.v26696,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 110), mark76, mark110, template434, [
       (EN.Certificate.SharedKeys.v25836, maskMove294), (EN.Certificate.SharedKeys.v26711,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 111), mark76, mark111, template434, [
       (EN.Certificate.SharedKeys.v25834, maskMove294), (EN.Certificate.SharedKeys.v26707,
       maskMove948)]⟩,
     ⟨(blockIndex 76), (blockIndex 132), mark76, mark132, template435, [
       (EN.Certificate.SharedKeys.v18297, maskMove407), (EN.Certificate.SharedKeys.v25667,
       maskMove1039)]⟩,
     ⟨(blockIndex 76), (blockIndex 133), mark76, mark133, template436, [
       (EN.Certificate.SharedKeys.v22231, maskMove409), (EN.Certificate.SharedKeys.v25792,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 134), mark76, mark134, template436, [
       (EN.Certificate.SharedKeys.v22257, maskMove409), (EN.Certificate.SharedKeys.v25827,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 135), mark76, mark135, template436, [
       (EN.Certificate.SharedKeys.v22263, maskMove409), (EN.Certificate.SharedKeys.v25831,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 136), mark76, mark136, template436, [
       (EN.Certificate.SharedKeys.v22262, maskMove409), (EN.Certificate.SharedKeys.v25822,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 137), mark76, mark137, template436, [
       (EN.Certificate.SharedKeys.v22252, maskMove409), (EN.Certificate.SharedKeys.v25816,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 138), mark76, mark138, template436, [
       (EN.Certificate.SharedKeys.v22239, maskMove409), (EN.Certificate.SharedKeys.v25801,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 139), mark76, mark139, template436, [
       (EN.Certificate.SharedKeys.v22264, maskMove409), (EN.Certificate.SharedKeys.v25836,
       maskMove1040)]⟩,
     ⟨(blockIndex 76), (blockIndex 140), mark76, mark140, template437, [
       (EN.Certificate.SharedKeys.v27448, maskMove421), (EN.Certificate.SharedKeys.v27764,
       maskMove1053)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), mark76, mark141, template437, [
       (EN.Certificate.SharedKeys.v27454, maskMove421), (EN.Certificate.SharedKeys.v27771,
       maskMove1053)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), mark76, mark142, template437, [
       (EN.Certificate.SharedKeys.v27459, maskMove421), (EN.Certificate.SharedKeys.v27776,
       maskMove1053)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), mark76, mark143, template437, [
       (EN.Certificate.SharedKeys.v27459, maskMove422), (EN.Certificate.SharedKeys.v27781,
       maskMove1053)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), mark76, mark144, template437, [
       (EN.Certificate.SharedKeys.v27463, maskMove421), (EN.Certificate.SharedKeys.v27772,
       maskMove1054)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), mark76, mark145, template437, [
       (EN.Certificate.SharedKeys.v27463, maskMove422), (EN.Certificate.SharedKeys.v27777,
       maskMove1054)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), mark76, mark146, template438, [
       (EN.Certificate.SharedKeys.v27480, maskMove424), (EN.Certificate.SharedKeys.v27795,
       maskMove1056)]⟩] (by checked_rfl)

end Representatives9472

namespace Representatives9504


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 76), (blockIndex 147), mark76, mark147, template438, [
      (EN.Certificate.SharedKeys.v27487, maskMove424), (EN.Certificate.SharedKeys.v27802,
      maskMove1056)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), mark76, mark148, template438, [
       (EN.Certificate.SharedKeys.v27493, maskMove424), (EN.Certificate.SharedKeys.v27807,
       maskMove1056)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), mark76, mark149, template438, [
       (EN.Certificate.SharedKeys.v27472, maskMove424), (EN.Certificate.SharedKeys.v27787,
       maskMove1056)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), mark76, mark150, template438, [
       (EN.Certificate.SharedKeys.v27508, maskMove424), (EN.Certificate.SharedKeys.v27812,
       maskMove1056)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), mark76, mark151, template438, [
       (EN.Certificate.SharedKeys.v27498, maskMove424), (EN.Certificate.SharedKeys.v27803,
       maskMove1057)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), mark76, mark152, template438, [
       (EN.Certificate.SharedKeys.v27502, maskMove424), (EN.Certificate.SharedKeys.v27808,
       maskMove1057)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), mark76, mark153, template439, [
       (EN.Certificate.SharedKeys.v27480, maskMove432), (EN.Certificate.SharedKeys.v27852,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), mark76, mark154, template439, [
       (EN.Certificate.SharedKeys.v27505, maskMove432), (EN.Certificate.SharedKeys.v27857,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), mark76, mark155, template439, [
       (EN.Certificate.SharedKeys.v27508, maskMove432), (EN.Certificate.SharedKeys.v27861,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), mark76, mark156, template439, [
       (EN.Certificate.SharedKeys.v27493, maskMove432), (EN.Certificate.SharedKeys.v27866,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), mark76, mark157, template439, [
       (EN.Certificate.SharedKeys.v27472, maskMove432), (EN.Certificate.SharedKeys.v27822,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), mark76, mark158, template439, [
       (EN.Certificate.SharedKeys.v27502, maskMove432), (EN.Certificate.SharedKeys.v27839,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), mark76, mark159, template439, [
       (EN.Certificate.SharedKeys.v27498, maskMove432), (EN.Certificate.SharedKeys.v27846,
       maskMove1065)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), mark76, mark160, template440, [
       (EN.Certificate.SharedKeys.v27747, maskMove434), (EN.Certificate.SharedKeys.v27918,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), mark76, mark161, template440, [
       (EN.Certificate.SharedKeys.v27752, maskMove434), (EN.Certificate.SharedKeys.v27923,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), mark76, mark162, template440, [
       (EN.Certificate.SharedKeys.v27755, maskMove434), (EN.Certificate.SharedKeys.v27927,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), mark76, mark163, template440, [
       (EN.Certificate.SharedKeys.v27735, maskMove434), (EN.Certificate.SharedKeys.v27878,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), mark76, mark164, template440, [
       (EN.Certificate.SharedKeys.v27755, maskMove435), (EN.Certificate.SharedKeys.v27932,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), mark76, mark165, template440, [
       (EN.Certificate.SharedKeys.v27735, maskMove435), (EN.Certificate.SharedKeys.v27888,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), mark76, mark166, template440, [
       (EN.Certificate.SharedKeys.v27743, maskMove434), (EN.Certificate.SharedKeys.v27905,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), mark76, mark167, template440, [
       (EN.Certificate.SharedKeys.v27743, maskMove435), (EN.Certificate.SharedKeys.v27912,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), mark76, mark168, template441, [
       (EN.Certificate.SharedKeys.v19022, maskMove558), (EN.Certificate.SharedKeys.v26068,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), mark76, mark169, template441, [
       (EN.Certificate.SharedKeys.v19040, maskMove558), (EN.Certificate.SharedKeys.v26101,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), mark76, mark170, template441, [
       (EN.Certificate.SharedKeys.v19048, maskMove558), (EN.Certificate.SharedKeys.v26104,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), mark76, mark171, template441, [
       (EN.Certificate.SharedKeys.v19035, maskMove558), (EN.Certificate.SharedKeys.v26083,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 172), mark76, mark172, template441, [
       (EN.Certificate.SharedKeys.v19044, maskMove558), (EN.Certificate.SharedKeys.v26089,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 173), mark76, mark173, template441, [
       (EN.Certificate.SharedKeys.v19049, maskMove558), (EN.Certificate.SharedKeys.v26094,
       maskMove1243)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), mark76, mark174, template442, [
       (EN.Certificate.SharedKeys.v22714, maskMove560), (EN.Certificate.SharedKeys.v26606,
       maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), mark76, mark175, template442, [
       (EN.Certificate.SharedKeys.v22735, maskMove560), (EN.Certificate.SharedKeys.v26648,
       maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), mark76, mark176, template442, [
       (EN.Certificate.SharedKeys.v22746, maskMove560), (EN.Certificate.SharedKeys.v26650,
       maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 177), mark76, mark177, template442, [
       (EN.Certificate.SharedKeys.v22745, maskMove560), (EN.Certificate.SharedKeys.v26630,
       maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), mark76, mark178, template442, [
       (EN.Certificate.SharedKeys.v22729, maskMove560), (EN.Certificate.SharedKeys.v26623,
       maskMove1245)]⟩] (by checked_rfl)

end Representatives9504

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9536


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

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
    [⟨(blockIndex 76), (blockIndex 179), mark76, mark179, template442, [
      (EN.Certificate.SharedKeys.v22740, maskMove560), (EN.Certificate.SharedKeys.v26636,
      maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), mark76, mark180, template442, [
       (EN.Certificate.SharedKeys.v22747, maskMove560), (EN.Certificate.SharedKeys.v26645,
       maskMove1245)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), mark76, mark181, template443, [
       (EN.Certificate.SharedKeys.v19204, maskMove572), (EN.Certificate.SharedKeys.v26123,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), mark76, mark182, template443, [
       (EN.Certificate.SharedKeys.v19218, maskMove572), (EN.Certificate.SharedKeys.v26156,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), mark76, mark183, template443, [
       (EN.Certificate.SharedKeys.v19222, maskMove572), (EN.Certificate.SharedKeys.v26159,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), mark76, mark184, template443, [
       (EN.Certificate.SharedKeys.v19214, maskMove572), (EN.Certificate.SharedKeys.v26138,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), mark76, mark185, template443, [
       (EN.Certificate.SharedKeys.v19204, maskMove573), (EN.Certificate.SharedKeys.v26114,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), mark76, mark186, template443, [
       (EN.Certificate.SharedKeys.v19218, maskMove573), (EN.Certificate.SharedKeys.v26144,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), mark76, mark187, template443, [
       (EN.Certificate.SharedKeys.v19222, maskMove573), (EN.Certificate.SharedKeys.v26149,
       maskMove1257)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), mark76, mark188, template444, [
       (EN.Certificate.SharedKeys.v22815, maskMove575), (EN.Certificate.SharedKeys.v26672,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), mark76, mark189, template444, [
       (EN.Certificate.SharedKeys.v22832, maskMove575), (EN.Certificate.SharedKeys.v26714,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), mark76, mark190, template444, [
       (EN.Certificate.SharedKeys.v22838, maskMove575), (EN.Certificate.SharedKeys.v26716,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), mark76, mark191, template444, [
       (EN.Certificate.SharedKeys.v22837, maskMove575), (EN.Certificate.SharedKeys.v26696,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), mark76, mark192, template444, [
       (EN.Certificate.SharedKeys.v22827, maskMove575), (EN.Certificate.SharedKeys.v26689,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), mark76, mark193, template444, [
       (EN.Certificate.SharedKeys.v22815, maskMove576), (EN.Certificate.SharedKeys.v26662,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), mark76, mark194, template444, [
       (EN.Certificate.SharedKeys.v22832, maskMove576), (EN.Certificate.SharedKeys.v26702,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), mark76, mark195, template444, [
       (EN.Certificate.SharedKeys.v22838, maskMove576), (EN.Certificate.SharedKeys.v26711,
       maskMove1260)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), mark76, mark196, template445, [
       (EN.Certificate.SharedKeys.v27764, maskMove612), (EN.Certificate.SharedKeys.v27955,
       maskMove1291)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), mark76, mark197, template445, [
       (EN.Certificate.SharedKeys.v27779, maskMove612), (EN.Certificate.SharedKeys.v27960,
       maskMove1291)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), mark76, mark198, template445, [
       (EN.Certificate.SharedKeys.v27781, maskMove612), (EN.Certificate.SharedKeys.v27963,
       maskMove1291)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), mark76, mark199, template445, [
       (EN.Certificate.SharedKeys.v27776, maskMove612), (EN.Certificate.SharedKeys.v27963,
       maskMove1292)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), mark76, mark200, template445, [
       (EN.Certificate.SharedKeys.v27777, maskMove611), (EN.Certificate.SharedKeys.v27951,
       maskMove1291)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), mark76, mark201, template445, [
       (EN.Certificate.SharedKeys.v27765, maskMove611), (EN.Certificate.SharedKeys.v27943,
       maskMove1292)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), mark76, mark202, template445, [
       (EN.Certificate.SharedKeys.v27772, maskMove611), (EN.Certificate.SharedKeys.v27951,
       maskMove1292)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), mark76, mark203, template446, [
       (EN.Certificate.SharedKeys.v27852, maskMove614), (EN.Certificate.SharedKeys.v28015,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), mark76, mark204, template446, [
       (EN.Certificate.SharedKeys.v27864, maskMove614), (EN.Certificate.SharedKeys.v28020,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 205), mark76, mark205, template446, [
       (EN.Certificate.SharedKeys.v27866, maskMove614), (EN.Certificate.SharedKeys.v28024,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), mark76, mark206, template446, [
       (EN.Certificate.SharedKeys.v27822, maskMove614), (EN.Certificate.SharedKeys.v27975,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), mark76, mark207, template446, [
       (EN.Certificate.SharedKeys.v27861, maskMove614), (EN.Certificate.SharedKeys.v28029,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), mark76, mark208, template446, [
       (EN.Certificate.SharedKeys.v27846, maskMove614), (EN.Certificate.SharedKeys.v28002,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), mark76, mark209, template446, [
       (EN.Certificate.SharedKeys.v27831, maskMove614), (EN.Certificate.SharedKeys.v27994,
       maskMove1294)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), mark76, mark210, template446, [
       (EN.Certificate.SharedKeys.v27839, maskMove614), (EN.Certificate.SharedKeys.v28009,
       maskMove1294)]⟩] (by checked_rfl)

end Representatives9536

namespace Representatives9568


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 211), mark76, mark211, template447, [
      (EN.Certificate.SharedKeys.v27795, maskMove623), (EN.Certificate.SharedKeys.v28015,
      maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), mark76, mark212, template447, [
       (EN.Certificate.SharedKeys.v27810, maskMove623), (EN.Certificate.SharedKeys.v28027,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), mark76, mark213, template447, [
       (EN.Certificate.SharedKeys.v27812, maskMove623), (EN.Certificate.SharedKeys.v28029,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), mark76, mark214, template447, [
       (EN.Certificate.SharedKeys.v27807, maskMove623), (EN.Certificate.SharedKeys.v28024,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), mark76, mark215, template447, [
       (EN.Certificate.SharedKeys.v27787, maskMove623), (EN.Certificate.SharedKeys.v27975,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), mark76, mark216, template447, [
       (EN.Certificate.SharedKeys.v27808, maskMove622), (EN.Certificate.SharedKeys.v28009,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), mark76, mark217, template447, [
       (EN.Certificate.SharedKeys.v27796, maskMove622), (EN.Certificate.SharedKeys.v27985,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), mark76, mark218, template447, [
       (EN.Certificate.SharedKeys.v27803, maskMove622), (EN.Certificate.SharedKeys.v28002,
       maskMove1304)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), mark76, mark219, template448, [
       (EN.Certificate.SharedKeys.v27918, maskMove625), (EN.Certificate.SharedKeys.v28064,
       maskMove1306)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), mark76, mark220, template448, [
       (EN.Certificate.SharedKeys.v27930, maskMove625), (EN.Certificate.SharedKeys.v28069,
       maskMove1306)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), mark76, mark221, template448, [
       (EN.Certificate.SharedKeys.v27932, maskMove625), (EN.Certificate.SharedKeys.v28072,
       maskMove1306)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), mark76, mark222, template448, [
       (EN.Certificate.SharedKeys.v27888, maskMove625), (EN.Certificate.SharedKeys.v28042,
       maskMove1306)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), mark76, mark223, template448, [
       (EN.Certificate.SharedKeys.v27927, maskMove625), (EN.Certificate.SharedKeys.v28072,
       maskMove1307)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), mark76, mark224, template448, [
       (EN.Certificate.SharedKeys.v27878, maskMove625), (EN.Certificate.SharedKeys.v28042,
       maskMove1307)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), mark76, mark225, template448, [
       (EN.Certificate.SharedKeys.v27912, maskMove625), (EN.Certificate.SharedKeys.v28060,
       maskMove1306)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), mark76, mark226, template448, [
       (EN.Certificate.SharedKeys.v27897, maskMove625), (EN.Certificate.SharedKeys.v28052,
       maskMove1307)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), mark76, mark227, template448, [
       (EN.Certificate.SharedKeys.v27905, maskMove625), (EN.Certificate.SharedKeys.v28060,
       maskMove1307)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), mark77, mark77, template449, [
       (EN.Certificate.SharedKeys.v18886, maskMove272), (EN.Certificate.SharedKeys.v22612,
       maskMove926)]⟩,
     ⟨(blockIndex 77), (blockIndex 78), mark77, mark78, template449, [
       (EN.Certificate.SharedKeys.v18887, maskMove272), (EN.Certificate.SharedKeys.v22614,
       maskMove926)]⟩,
     ⟨(blockIndex 77), (blockIndex 79), mark77, mark79, template449, [
       (EN.Certificate.SharedKeys.v18889, maskMove272), (EN.Certificate.SharedKeys.v22615,
       maskMove926)]⟩,
     ⟨(blockIndex 77), (blockIndex 80), mark77, mark80, template449, [
       (EN.Certificate.SharedKeys.v18888, maskMove273), (EN.Certificate.SharedKeys.v22613,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 81), mark77, mark81, template449, [
       (EN.Certificate.SharedKeys.v18891, maskMove272), (EN.Certificate.SharedKeys.v22617,
       maskMove926)]⟩,
     ⟨(blockIndex 77), (blockIndex 82), mark77, mark82, template449, [
       (EN.Certificate.SharedKeys.v18890, maskMove273), (EN.Certificate.SharedKeys.v22616,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 83), mark77, mark83, template449, [
       (EN.Certificate.SharedKeys.v18892, maskMove273), (EN.Certificate.SharedKeys.v22619,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 84), mark77, mark84, template450, [
       (EN.Certificate.SharedKeys.v25668, maskMove281), (EN.Certificate.SharedKeys.v26171,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 85), mark77, mark85, template450, [
       (EN.Certificate.SharedKeys.v25669, maskMove281), (EN.Certificate.SharedKeys.v26172,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 86), mark77, mark86, template450, [
       (EN.Certificate.SharedKeys.v25671, maskMove281), (EN.Certificate.SharedKeys.v26173,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 87), mark77, mark87, template450, [
       (EN.Certificate.SharedKeys.v25673, maskMove281), (EN.Certificate.SharedKeys.v26179,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 88), mark77, mark88, template450, [
       (EN.Certificate.SharedKeys.v25675, maskMove281), (EN.Certificate.SharedKeys.v26175,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 89), mark77, mark89, template450, [
       (EN.Certificate.SharedKeys.v25674, maskMove281), (EN.Certificate.SharedKeys.v26176,
       maskMove935)]⟩,
     ⟨(blockIndex 77), (blockIndex 90), mark77, mark90, template451, [
       (EN.Certificate.SharedKeys.v25695, maskMove285), (EN.Certificate.SharedKeys.v26237,
       maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 91), mark77, mark91, template451, [
       (EN.Certificate.SharedKeys.v25697, maskMove285), (EN.Certificate.SharedKeys.v26238,
       maskMove937)]⟩] (by checked_rfl)

end Representatives9568

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9600


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 92), mark77, mark92, template451, [
      (EN.Certificate.SharedKeys.v25699, maskMove285), (EN.Certificate.SharedKeys.v26239,
      maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 93), mark77, mark93, template451, [
       (EN.Certificate.SharedKeys.v25696, maskMove285), (EN.Certificate.SharedKeys.v26218,
       maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 94), mark77, mark94, template451, [
       (EN.Certificate.SharedKeys.v25701, maskMove285), (EN.Certificate.SharedKeys.v26245,
       maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 95), mark77, mark95, template451, [
       (EN.Certificate.SharedKeys.v25703, maskMove285), (EN.Certificate.SharedKeys.v26241,
       maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 96), mark77, mark96, template451, [
       (EN.Certificate.SharedKeys.v25702, maskMove285), (EN.Certificate.SharedKeys.v26242,
       maskMove937)]⟩,
     ⟨(blockIndex 77), (blockIndex 97), mark77, mark97, template452, [
       (EN.Certificate.SharedKeys.v25865, maskMove293), (EN.Certificate.SharedKeys.v26839,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 98), mark77, mark98, template452, [
       (EN.Certificate.SharedKeys.v25866, maskMove293), (EN.Certificate.SharedKeys.v26841,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 99), mark77, mark99, template452, [
       (EN.Certificate.SharedKeys.v25868, maskMove293), (EN.Certificate.SharedKeys.v26842,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 100), mark77, mark100, template452, [
       (EN.Certificate.SharedKeys.v25871, maskMove293), (EN.Certificate.SharedKeys.v26848,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 101), mark77, mark101, template452, [
       (EN.Certificate.SharedKeys.v25869, maskMove293), (EN.Certificate.SharedKeys.v26843,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 102), mark77, mark102, template452, [
       (EN.Certificate.SharedKeys.v25873, maskMove293), (EN.Certificate.SharedKeys.v26846,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 103), mark77, mark103, template452, [
       (EN.Certificate.SharedKeys.v25872, maskMove293), (EN.Certificate.SharedKeys.v26845,
       maskMove947)]⟩,
     ⟨(blockIndex 77), (blockIndex 104), mark77, mark104, template453, [
       (EN.Certificate.SharedKeys.v25920, maskMove295), (EN.Certificate.SharedKeys.v26917,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 105), mark77, mark105, template453, [
       (EN.Certificate.SharedKeys.v25922, maskMove295), (EN.Certificate.SharedKeys.v26919,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 106), mark77, mark106, template453, [
       (EN.Certificate.SharedKeys.v25924, maskMove295), (EN.Certificate.SharedKeys.v26920,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 107), mark77, mark107, template453, [
       (EN.Certificate.SharedKeys.v25921, maskMove295), (EN.Certificate.SharedKeys.v26906,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 108), mark77, mark108, template453, [
       (EN.Certificate.SharedKeys.v25927, maskMove295), (EN.Certificate.SharedKeys.v26926,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 109), mark77, mark109, template453, [
       (EN.Certificate.SharedKeys.v25925, maskMove295), (EN.Certificate.SharedKeys.v26921,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 110), mark77, mark110, template453, [
       (EN.Certificate.SharedKeys.v25929, maskMove295), (EN.Certificate.SharedKeys.v26924,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 111), mark77, mark111, template453, [
       (EN.Certificate.SharedKeys.v25928, maskMove295), (EN.Certificate.SharedKeys.v26923,
       maskMove949)]⟩,
     ⟨(blockIndex 77), (blockIndex 133), mark77, mark133, template454, [
       (EN.Certificate.SharedKeys.v24237, maskMove411), (EN.Certificate.SharedKeys.v26459,
       maskMove1042)]⟩,
     ⟨(blockIndex 77), (blockIndex 134), mark77, mark134, template454, [
       (EN.Certificate.SharedKeys.v24241, maskMove410), (EN.Certificate.SharedKeys.v26463,
       maskMove1041)]⟩,
     ⟨(blockIndex 77), (blockIndex 135), mark77, mark135, template454, [
       (EN.Certificate.SharedKeys.v24241, maskMove411), (EN.Certificate.SharedKeys.v26463,
       maskMove1042)]⟩,
     ⟨(blockIndex 77), (blockIndex 136), mark77, mark136, template454, [
       (EN.Certificate.SharedKeys.v24240, maskMove410), (EN.Certificate.SharedKeys.v26462,
       maskMove1041)]⟩,
     ⟨(blockIndex 77), (blockIndex 137), mark77, mark137, template454, [
       (EN.Certificate.SharedKeys.v24239, maskMove411), (EN.Certificate.SharedKeys.v26461,
       maskMove1042)]⟩,
     ⟨(blockIndex 77), (blockIndex 138), mark77, mark138, template454, [
       (EN.Certificate.SharedKeys.v24238, maskMove410), (EN.Certificate.SharedKeys.v26460,
       maskMove1041)]⟩,
     ⟨(blockIndex 77), (blockIndex 139), mark77, mark139, template454, [
       (EN.Certificate.SharedKeys.v24242, maskMove410), (EN.Certificate.SharedKeys.v26465,
       maskMove1041)]⟩,
     ⟨(blockIndex 77), (blockIndex 140), mark77, mark140, template455, [
       (EN.Certificate.SharedKeys.v27519, maskMove423), (EN.Certificate.SharedKeys.v27823,
       maskMove1055)]⟩,
     ⟨(blockIndex 77), (blockIndex 141), mark77, mark141, template455, [
       (EN.Certificate.SharedKeys.v27520, maskMove423), (EN.Certificate.SharedKeys.v27824,
       maskMove1055)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), mark77, mark142, template455, [
       (EN.Certificate.SharedKeys.v27521, maskMove423), (EN.Certificate.SharedKeys.v27825,
       maskMove1055)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), mark77, mark143, template455, [
       (EN.Certificate.SharedKeys.v27526, maskMove423), (EN.Certificate.SharedKeys.v27831,
       maskMove1055)]⟩,
     ⟨(blockIndex 77), (blockIndex 144), mark77, mark144, template455, [
       (EN.Certificate.SharedKeys.v27522, maskMove423), (EN.Certificate.SharedKeys.v27827,
       maskMove1055)]⟩] (by checked_rfl)

end Representatives9600

namespace Representatives9632


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 145), mark77, mark145, template455, [
      (EN.Certificate.SharedKeys.v27523, maskMove423), (EN.Certificate.SharedKeys.v27828,
      maskMove1055)]⟩,
     ⟨(blockIndex 77), (blockIndex 146), mark77, mark146, template456, [
       (EN.Certificate.SharedKeys.v27574, maskMove425), (EN.Certificate.SharedKeys.v27889,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 147), mark77, mark147, template456, [
       (EN.Certificate.SharedKeys.v27575, maskMove425), (EN.Certificate.SharedKeys.v27890,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 148), mark77, mark148, template456, [
       (EN.Certificate.SharedKeys.v27576, maskMove425), (EN.Certificate.SharedKeys.v27891,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 149), mark77, mark149, template456, [
       (EN.Certificate.SharedKeys.v27557, maskMove425), (EN.Certificate.SharedKeys.v27870,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), mark77, mark150, template456, [
       (EN.Certificate.SharedKeys.v27581, maskMove425), (EN.Certificate.SharedKeys.v27897,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), mark77, mark151, template456, [
       (EN.Certificate.SharedKeys.v27577, maskMove425), (EN.Certificate.SharedKeys.v27893,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 152), mark77, mark152, template456, [
       (EN.Certificate.SharedKeys.v27578, maskMove425), (EN.Certificate.SharedKeys.v27894,
       maskMove1058)]⟩,
     ⟨(blockIndex 77), (blockIndex 153), mark77, mark153, template457, [
       (EN.Certificate.SharedKeys.v28322, maskMove433), (EN.Certificate.SharedKeys.v29014,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 154), mark77, mark154, template457, [
       (EN.Certificate.SharedKeys.v28323, maskMove433), (EN.Certificate.SharedKeys.v29015,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 155), mark77, mark155, template457, [
       (EN.Certificate.SharedKeys.v28324, maskMove433), (EN.Certificate.SharedKeys.v29016,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 156), mark77, mark156, template457, [
       (EN.Certificate.SharedKeys.v28330, maskMove433), (EN.Certificate.SharedKeys.v29022,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 157), mark77, mark157, template457, [
       (EN.Certificate.SharedKeys.v28325, maskMove433), (EN.Certificate.SharedKeys.v29007,
       maskMove1067)]⟩,
     ⟨(blockIndex 77), (blockIndex 158), mark77, mark158, template457, [
       (EN.Certificate.SharedKeys.v28326, maskMove433), (EN.Certificate.SharedKeys.v29018,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 159), mark77, mark159, template457, [
       (EN.Certificate.SharedKeys.v28327, maskMove433), (EN.Certificate.SharedKeys.v29019,
       maskMove1066)]⟩,
     ⟨(blockIndex 77), (blockIndex 160), mark77, mark160, template458, [
       (EN.Certificate.SharedKeys.v28388, maskMove436), (EN.Certificate.SharedKeys.v29057,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 161), mark77, mark161, template458, [
       (EN.Certificate.SharedKeys.v28389, maskMove436), (EN.Certificate.SharedKeys.v29058,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 162), mark77, mark162, template458, [
       (EN.Certificate.SharedKeys.v28390, maskMove436), (EN.Certificate.SharedKeys.v29059,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 163), mark77, mark163, template458, [
       (EN.Certificate.SharedKeys.v28369, maskMove436), (EN.Certificate.SharedKeys.v29041,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 164), mark77, mark164, template458, [
       (EN.Certificate.SharedKeys.v28396, maskMove436), (EN.Certificate.SharedKeys.v29065,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 165), mark77, mark165, template458, [
       (EN.Certificate.SharedKeys.v28391, maskMove436), (EN.Certificate.SharedKeys.v29050,
       maskMove1070)]⟩,
     ⟨(blockIndex 77), (blockIndex 166), mark77, mark166, template458, [
       (EN.Certificate.SharedKeys.v28392, maskMove436), (EN.Certificate.SharedKeys.v29061,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 167), mark77, mark167, template458, [
       (EN.Certificate.SharedKeys.v28393, maskMove436), (EN.Certificate.SharedKeys.v29062,
       maskMove1069)]⟩,
     ⟨(blockIndex 77), (blockIndex 168), mark77, mark168, template459, [
       (EN.Certificate.SharedKeys.v25982, maskMove559), (EN.Certificate.SharedKeys.v28135,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 169), mark77, mark169, template459, [
       (EN.Certificate.SharedKeys.v25985, maskMove559), (EN.Certificate.SharedKeys.v28137,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 170), mark77, mark170, template459, [
       (EN.Certificate.SharedKeys.v25986, maskMove559), (EN.Certificate.SharedKeys.v28138,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 171), mark77, mark171, template459, [
       (EN.Certificate.SharedKeys.v25984, maskMove559), (EN.Certificate.SharedKeys.v28143,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 172), mark77, mark172, template459, [
       (EN.Certificate.SharedKeys.v25988, maskMove559), (EN.Certificate.SharedKeys.v28140,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 173), mark77, mark173, template459, [
       (EN.Certificate.SharedKeys.v25990, maskMove559), (EN.Certificate.SharedKeys.v28141,
       maskMove1244)]⟩,
     ⟨(blockIndex 77), (blockIndex 174), mark77, mark174, template460, [
       (EN.Certificate.SharedKeys.v26542, maskMove561), (EN.Certificate.SharedKeys.v28201,
       maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 175), mark77, mark175, template460, [
       (EN.Certificate.SharedKeys.v26546, maskMove561), (EN.Certificate.SharedKeys.v28203,
       maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 176), mark77, mark176, template460, [
       (EN.Certificate.SharedKeys.v26548, maskMove561), (EN.Certificate.SharedKeys.v28204,
       maskMove1246)]⟩] (by checked_rfl)

end Representatives9632

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9664


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 177), mark77, mark177, template460, [
      (EN.Certificate.SharedKeys.v26545, maskMove561), (EN.Certificate.SharedKeys.v28191,
      maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 178), mark77, mark178, template460, [
       (EN.Certificate.SharedKeys.v26544, maskMove561), (EN.Certificate.SharedKeys.v28209,
       maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 179), mark77, mark179, template460, [
       (EN.Certificate.SharedKeys.v26549, maskMove561), (EN.Certificate.SharedKeys.v28206,
       maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 180), mark77, mark180, template460, [
       (EN.Certificate.SharedKeys.v26550, maskMove561), (EN.Certificate.SharedKeys.v28207,
       maskMove1246)]⟩,
     ⟨(blockIndex 77), (blockIndex 181), mark77, mark181, template461, [
       (EN.Certificate.SharedKeys.v26106, maskMove574), (EN.Certificate.SharedKeys.v28919,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 182), mark77, mark182, template461, [
       (EN.Certificate.SharedKeys.v26110, maskMove574), (EN.Certificate.SharedKeys.v28921,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 183), mark77, mark183, template461, [
       (EN.Certificate.SharedKeys.v26111, maskMove574), (EN.Certificate.SharedKeys.v28922,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 184), mark77, mark184, template461, [
       (EN.Certificate.SharedKeys.v26109, maskMove574), (EN.Certificate.SharedKeys.v28928,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 185), mark77, mark185, template461, [
       (EN.Certificate.SharedKeys.v26107, maskMove574), (EN.Certificate.SharedKeys.v28923,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 186), mark77, mark186, template461, [
       (EN.Certificate.SharedKeys.v26113, maskMove574), (EN.Certificate.SharedKeys.v28925,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 187), mark77, mark187, template461, [
       (EN.Certificate.SharedKeys.v26115, maskMove574), (EN.Certificate.SharedKeys.v28926,
       maskMove1258)]⟩,
     ⟨(blockIndex 77), (blockIndex 188), mark77, mark188, template462, [
       (EN.Certificate.SharedKeys.v26652, maskMove577), (EN.Certificate.SharedKeys.v28965,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 189), mark77, mark189, template462, [
       (EN.Certificate.SharedKeys.v26657, maskMove577), (EN.Certificate.SharedKeys.v28967,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 190), mark77, mark190, template462, [
       (EN.Certificate.SharedKeys.v26659, maskMove577), (EN.Certificate.SharedKeys.v28968,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 191), mark77, mark191, template462, [
       (EN.Certificate.SharedKeys.v26656, maskMove577), (EN.Certificate.SharedKeys.v28958,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 192), mark77, mark192, template462, [
       (EN.Certificate.SharedKeys.v26655, maskMove577), (EN.Certificate.SharedKeys.v28974,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 193), mark77, mark193, template462, [
       (EN.Certificate.SharedKeys.v26653, maskMove577), (EN.Certificate.SharedKeys.v28969,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 194), mark77, mark194, template462, [
       (EN.Certificate.SharedKeys.v26660, maskMove577), (EN.Certificate.SharedKeys.v28971,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 195), mark77, mark195, template462, [
       (EN.Certificate.SharedKeys.v26661, maskMove577), (EN.Certificate.SharedKeys.v28972,
       maskMove1261)]⟩,
     ⟨(blockIndex 77), (blockIndex 196), mark77, mark196, template463, [
       (EN.Certificate.SharedKeys.v29109, maskMove613), (EN.Certificate.SharedKeys.v29385,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 197), mark77, mark197, template463, [
       (EN.Certificate.SharedKeys.v29111, maskMove613), (EN.Certificate.SharedKeys.v29387,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 198), mark77, mark198, template463, [
       (EN.Certificate.SharedKeys.v29112, maskMove613), (EN.Certificate.SharedKeys.v29388,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 199), mark77, mark199, template463, [
       (EN.Certificate.SharedKeys.v29114, maskMove613), (EN.Certificate.SharedKeys.v29390,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 200), mark77, mark200, template463, [
       (EN.Certificate.SharedKeys.v29094, maskMove613), (EN.Certificate.SharedKeys.v29370,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 201), mark77, mark201, template463, [
       (EN.Certificate.SharedKeys.v29085, maskMove613), (EN.Certificate.SharedKeys.v29361,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 202), mark77, mark202, template463, [
       (EN.Certificate.SharedKeys.v29102, maskMove613), (EN.Certificate.SharedKeys.v29378,
       maskMove1293)]⟩,
     ⟨(blockIndex 77), (blockIndex 203), mark77, mark203, template464, [
       (EN.Certificate.SharedKeys.v29175, maskMove615), (EN.Certificate.SharedKeys.v29463,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 204), mark77, mark204, template464, [
       (EN.Certificate.SharedKeys.v29177, maskMove615), (EN.Certificate.SharedKeys.v29465,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 205), mark77, mark205, template464, [
       (EN.Certificate.SharedKeys.v29178, maskMove615), (EN.Certificate.SharedKeys.v29466,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 206), mark77, mark206, template464, [
       (EN.Certificate.SharedKeys.v29141, maskMove615), (EN.Certificate.SharedKeys.v29418,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 207), mark77, mark207, template464, [
       (EN.Certificate.SharedKeys.v29180, maskMove615), (EN.Certificate.SharedKeys.v29468,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 208), mark77, mark208, template464, [
       (EN.Certificate.SharedKeys.v29160, maskMove615), (EN.Certificate.SharedKeys.v29448,
       maskMove1295)]⟩] (by checked_rfl)

end Representatives9664

namespace Representatives9696


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 209), mark77, mark209, template464, [
      (EN.Certificate.SharedKeys.v29151, maskMove615), (EN.Certificate.SharedKeys.v29439,
      maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 210), mark77, mark210, template464, [
       (EN.Certificate.SharedKeys.v29168, maskMove615), (EN.Certificate.SharedKeys.v29456,
       maskMove1295)]⟩,
     ⟨(blockIndex 77), (blockIndex 211), mark77, mark211, template465, [
       (EN.Certificate.SharedKeys.v29241, maskMove624), (EN.Certificate.SharedKeys.v29541,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 212), mark77, mark212, template465, [
       (EN.Certificate.SharedKeys.v29243, maskMove624), (EN.Certificate.SharedKeys.v29543,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 213), mark77, mark213, template465, [
       (EN.Certificate.SharedKeys.v29244, maskMove624), (EN.Certificate.SharedKeys.v29544,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 214), mark77, mark214, template465, [
       (EN.Certificate.SharedKeys.v29246, maskMove624), (EN.Certificate.SharedKeys.v29546,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 215), mark77, mark215, template465, [
       (EN.Certificate.SharedKeys.v29207, maskMove624), (EN.Certificate.SharedKeys.v29496,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 216), mark77, mark216, template465, [
       (EN.Certificate.SharedKeys.v29226, maskMove624), (EN.Certificate.SharedKeys.v29526,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 217), mark77, mark217, template465, [
       (EN.Certificate.SharedKeys.v29217, maskMove624), (EN.Certificate.SharedKeys.v29517,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 218), mark77, mark218, template465, [
       (EN.Certificate.SharedKeys.v29234, maskMove624), (EN.Certificate.SharedKeys.v29534,
       maskMove1305)]⟩,
     ⟨(blockIndex 77), (blockIndex 219), mark77, mark219, template466, [
       (EN.Certificate.SharedKeys.v29319, maskMove626), (EN.Certificate.SharedKeys.v29632,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 220), mark77, mark220, template466, [
       (EN.Certificate.SharedKeys.v29321, maskMove626), (EN.Certificate.SharedKeys.v29634,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 221), mark77, mark221, template466, [
       (EN.Certificate.SharedKeys.v29322, maskMove626), (EN.Certificate.SharedKeys.v29635,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 222), mark77, mark222, template466, [
       (EN.Certificate.SharedKeys.v29274, maskMove626), (EN.Certificate.SharedKeys.v29575,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 223), mark77, mark223, template466, [
       (EN.Certificate.SharedKeys.v29324, maskMove626), (EN.Certificate.SharedKeys.v29637,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 224), mark77, mark224, template466, [
       (EN.Certificate.SharedKeys.v29285, maskMove626), (EN.Certificate.SharedKeys.v29587,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 225), mark77, mark225, template466, [
       (EN.Certificate.SharedKeys.v29304, maskMove626), (EN.Certificate.SharedKeys.v29617,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), mark77, mark226, template466, [
       (EN.Certificate.SharedKeys.v29295, maskMove626), (EN.Certificate.SharedKeys.v29608,
       maskMove1308)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), mark77, mark227, template466, [
       (EN.Certificate.SharedKeys.v29312, maskMove626), (EN.Certificate.SharedKeys.v29625,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 78), mark78, mark78, template449, [
       (EN.Certificate.SharedKeys.v18893, maskMove272), (EN.Certificate.SharedKeys.v22630,
       maskMove926)]⟩,
     ⟨(blockIndex 78), (blockIndex 79), mark78, mark79, template449, [
       (EN.Certificate.SharedKeys.v18895, maskMove272), (EN.Certificate.SharedKeys.v22631,
       maskMove926)]⟩,
     ⟨(blockIndex 78), (blockIndex 80), mark78, mark80, template449, [
       (EN.Certificate.SharedKeys.v18894, maskMove273), (EN.Certificate.SharedKeys.v22622,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 81), mark78, mark81, template449, [
       (EN.Certificate.SharedKeys.v18897, maskMove272), (EN.Certificate.SharedKeys.v22633,
       maskMove926)]⟩,
     ⟨(blockIndex 78), (blockIndex 82), mark78, mark82, template449, [
       (EN.Certificate.SharedKeys.v18896, maskMove273), (EN.Certificate.SharedKeys.v22632,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 83), mark78, mark83, template449, [
       (EN.Certificate.SharedKeys.v18898, maskMove273), (EN.Certificate.SharedKeys.v22635,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 84), mark78, mark84, template450, [
       (EN.Certificate.SharedKeys.v25669, maskMove281), (EN.Certificate.SharedKeys.v26172,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 85), mark78, mark85, template450, [
       (EN.Certificate.SharedKeys.v25668, maskMove282), (EN.Certificate.SharedKeys.v26180,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 86), mark78, mark86, template450, [
       (EN.Certificate.SharedKeys.v25671, maskMove282), (EN.Certificate.SharedKeys.v26181,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 87), mark78, mark87, template450, [
       (EN.Certificate.SharedKeys.v25674, maskMove282), (EN.Certificate.SharedKeys.v26187,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 88), mark78, mark88, template450, [
       (EN.Certificate.SharedKeys.v25675, maskMove282), (EN.Certificate.SharedKeys.v26183,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 89), mark78, mark89, template450, [
       (EN.Certificate.SharedKeys.v25673, maskMove282), (EN.Certificate.SharedKeys.v26184,
       maskMove935)]⟩,
     ⟨(blockIndex 78), (blockIndex 90), mark78, mark90, template451, [
       (EN.Certificate.SharedKeys.v25697, maskMove285), (EN.Certificate.SharedKeys.v26238,
       maskMove937)]⟩] (by checked_rfl)

end Representatives9696

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9728


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 91), mark78, mark91, template451, [
      (EN.Certificate.SharedKeys.v25705, maskMove285), (EN.Certificate.SharedKeys.v26246,
      maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 92), mark78, mark92, template451, [
       (EN.Certificate.SharedKeys.v25707, maskMove285), (EN.Certificate.SharedKeys.v26247,
       maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 93), mark78, mark93, template451, [
       (EN.Certificate.SharedKeys.v25698, maskMove286), (EN.Certificate.SharedKeys.v26219,
       maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 94), mark78, mark94, template451, [
       (EN.Certificate.SharedKeys.v25709, maskMove285), (EN.Certificate.SharedKeys.v26253,
       maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 95), mark78, mark95, template451, [
       (EN.Certificate.SharedKeys.v25711, maskMove285), (EN.Certificate.SharedKeys.v26249,
       maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 96), mark78, mark96, template451, [
       (EN.Certificate.SharedKeys.v25710, maskMove285), (EN.Certificate.SharedKeys.v26250,
       maskMove937)]⟩,
     ⟨(blockIndex 78), (blockIndex 97), mark78, mark97, template452, [
       (EN.Certificate.SharedKeys.v25866, maskMove293), (EN.Certificate.SharedKeys.v26841,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 98), mark78, mark98, template452, [
       (EN.Certificate.SharedKeys.v25875, maskMove293), (EN.Certificate.SharedKeys.v26860,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 99), mark78, mark99, template452, [
       (EN.Certificate.SharedKeys.v25877, maskMove293), (EN.Certificate.SharedKeys.v26861,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 100), mark78, mark100, template452, [
       (EN.Certificate.SharedKeys.v25880, maskMove293), (EN.Certificate.SharedKeys.v26867,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 101), mark78, mark101, template452, [
       (EN.Certificate.SharedKeys.v25878, maskMove293), (EN.Certificate.SharedKeys.v26862,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 102), mark78, mark102, template452, [
       (EN.Certificate.SharedKeys.v25882, maskMove293), (EN.Certificate.SharedKeys.v26865,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 103), mark78, mark103, template452, [
       (EN.Certificate.SharedKeys.v25881, maskMove293), (EN.Certificate.SharedKeys.v26864,
       maskMove947)]⟩,
     ⟨(blockIndex 78), (blockIndex 104), mark78, mark104, template453, [
       (EN.Certificate.SharedKeys.v25922, maskMove295), (EN.Certificate.SharedKeys.v26919,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 105), mark78, mark105, template453, [
       (EN.Certificate.SharedKeys.v25931, maskMove295), (EN.Certificate.SharedKeys.v26938,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 106), mark78, mark106, template453, [
       (EN.Certificate.SharedKeys.v25933, maskMove295), (EN.Certificate.SharedKeys.v26939,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 107), mark78, mark107, template453, [
       (EN.Certificate.SharedKeys.v25923, maskMove296), (EN.Certificate.SharedKeys.v26908,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 108), mark78, mark108, template453, [
       (EN.Certificate.SharedKeys.v25936, maskMove295), (EN.Certificate.SharedKeys.v26945,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 109), mark78, mark109, template453, [
       (EN.Certificate.SharedKeys.v25934, maskMove295), (EN.Certificate.SharedKeys.v26940,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 110), mark78, mark110, template453, [
       (EN.Certificate.SharedKeys.v25938, maskMove295), (EN.Certificate.SharedKeys.v26943,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 111), mark78, mark111, template453, [
       (EN.Certificate.SharedKeys.v25937, maskMove295), (EN.Certificate.SharedKeys.v26942,
       maskMove949)]⟩,
     ⟨(blockIndex 78), (blockIndex 134), mark78, mark134, template454, [
       (EN.Certificate.SharedKeys.v24262, maskMove410), (EN.Certificate.SharedKeys.v26488,
       maskMove1041)]⟩,
     ⟨(blockIndex 78), (blockIndex 135), mark78, mark135, template454, [
       (EN.Certificate.SharedKeys.v24263, maskMove411), (EN.Certificate.SharedKeys.v26489,
       maskMove1042)]⟩,
     ⟨(blockIndex 78), (blockIndex 136), mark78, mark136, template454, [
       (EN.Certificate.SharedKeys.v24258, maskMove410), (EN.Certificate.SharedKeys.v26483,
       maskMove1041)]⟩,
     ⟨(blockIndex 78), (blockIndex 137), mark78, mark137, template454, [
       (EN.Certificate.SharedKeys.v24254, maskMove410), (EN.Certificate.SharedKeys.v26478,
       maskMove1041)]⟩,
     ⟨(blockIndex 78), (blockIndex 138), mark78, mark138, template454, [
       (EN.Certificate.SharedKeys.v24248, maskMove410), (EN.Certificate.SharedKeys.v26471,
       maskMove1041)]⟩,
     ⟨(blockIndex 78), (blockIndex 139), mark78, mark139, template454, [
       (EN.Certificate.SharedKeys.v24264, maskMove410), (EN.Certificate.SharedKeys.v26491,
       maskMove1041)]⟩,
     ⟨(blockIndex 78), (blockIndex 140), mark78, mark140, template455, [
       (EN.Certificate.SharedKeys.v27520, maskMove423), (EN.Certificate.SharedKeys.v27824,
       maskMove1055)]⟩,
     ⟨(blockIndex 78), (blockIndex 141), mark78, mark141, template455, [
       (EN.Certificate.SharedKeys.v27527, maskMove423), (EN.Certificate.SharedKeys.v27832,
       maskMove1055)]⟩,
     ⟨(blockIndex 78), (blockIndex 142), mark78, mark142, template455, [
       (EN.Certificate.SharedKeys.v27528, maskMove423), (EN.Certificate.SharedKeys.v27833,
       maskMove1055)]⟩,
     ⟨(blockIndex 78), (blockIndex 143), mark78, mark143, template455, [
       (EN.Certificate.SharedKeys.v27533, maskMove423), (EN.Certificate.SharedKeys.v27839,
       maskMove1055)]⟩,
     ⟨(blockIndex 78), (blockIndex 144), mark78, mark144, template455, [
       (EN.Certificate.SharedKeys.v27529, maskMove423), (EN.Certificate.SharedKeys.v27835,
       maskMove1055)]⟩] (by checked_rfl)

end Representatives9728

namespace Representatives9760


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 145), mark78, mark145, template455, [
      (EN.Certificate.SharedKeys.v27530, maskMove423), (EN.Certificate.SharedKeys.v27836,
      maskMove1055)]⟩,
     ⟨(blockIndex 78), (blockIndex 146), mark78, mark146, template456, [
       (EN.Certificate.SharedKeys.v27575, maskMove425), (EN.Certificate.SharedKeys.v27890,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 147), mark78, mark147, template456, [
       (EN.Certificate.SharedKeys.v27582, maskMove425), (EN.Certificate.SharedKeys.v27898,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 148), mark78, mark148, template456, [
       (EN.Certificate.SharedKeys.v27583, maskMove425), (EN.Certificate.SharedKeys.v27899,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 149), mark78, mark149, template456, [
       (EN.Certificate.SharedKeys.v27558, maskMove425), (EN.Certificate.SharedKeys.v27871,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 150), mark78, mark150, template456, [
       (EN.Certificate.SharedKeys.v27588, maskMove425), (EN.Certificate.SharedKeys.v27905,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 151), mark78, mark151, template456, [
       (EN.Certificate.SharedKeys.v27584, maskMove425), (EN.Certificate.SharedKeys.v27901,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 152), mark78, mark152, template456, [
       (EN.Certificate.SharedKeys.v27585, maskMove425), (EN.Certificate.SharedKeys.v27902,
       maskMove1058)]⟩,
     ⟨(blockIndex 78), (blockIndex 153), mark78, mark153, template457, [
       (EN.Certificate.SharedKeys.v28323, maskMove433), (EN.Certificate.SharedKeys.v29015,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 154), mark78, mark154, template457, [
       (EN.Certificate.SharedKeys.v28331, maskMove433), (EN.Certificate.SharedKeys.v29023,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 155), mark78, mark155, template457, [
       (EN.Certificate.SharedKeys.v28332, maskMove433), (EN.Certificate.SharedKeys.v29024,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 156), mark78, mark156, template457, [
       (EN.Certificate.SharedKeys.v28338, maskMove433), (EN.Certificate.SharedKeys.v29029,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 157), mark78, mark157, template457, [
       (EN.Certificate.SharedKeys.v28333, maskMove433), (EN.Certificate.SharedKeys.v29009,
       maskMove1067)]⟩,
     ⟨(blockIndex 78), (blockIndex 158), mark78, mark158, template457, [
       (EN.Certificate.SharedKeys.v28334, maskMove433), (EN.Certificate.SharedKeys.v29025,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 159), mark78, mark159, template457, [
       (EN.Certificate.SharedKeys.v28335, maskMove433), (EN.Certificate.SharedKeys.v29026,
       maskMove1066)]⟩,
     ⟨(blockIndex 78), (blockIndex 160), mark78, mark160, template458, [
       (EN.Certificate.SharedKeys.v28389, maskMove436), (EN.Certificate.SharedKeys.v29058,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 161), mark78, mark161, template458, [
       (EN.Certificate.SharedKeys.v28397, maskMove436), (EN.Certificate.SharedKeys.v29066,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 162), mark78, mark162, template458, [
       (EN.Certificate.SharedKeys.v28398, maskMove436), (EN.Certificate.SharedKeys.v29067,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 163), mark78, mark163, template458, [
       (EN.Certificate.SharedKeys.v28370, maskMove436), (EN.Certificate.SharedKeys.v29042,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 164), mark78, mark164, template458, [
       (EN.Certificate.SharedKeys.v28404, maskMove436), (EN.Certificate.SharedKeys.v29072,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 165), mark78, mark165, template458, [
       (EN.Certificate.SharedKeys.v28399, maskMove436), (EN.Certificate.SharedKeys.v29052,
       maskMove1070)]⟩,
     ⟨(blockIndex 78), (blockIndex 166), mark78, mark166, template458, [
       (EN.Certificate.SharedKeys.v28400, maskMove436), (EN.Certificate.SharedKeys.v29068,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 167), mark78, mark167, template458, [
       (EN.Certificate.SharedKeys.v28401, maskMove436), (EN.Certificate.SharedKeys.v29069,
       maskMove1069)]⟩,
     ⟨(blockIndex 78), (blockIndex 168), mark78, mark168, template459, [
       (EN.Certificate.SharedKeys.v25985, maskMove559), (EN.Certificate.SharedKeys.v28137,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 169), mark78, mark169, template459, [
       (EN.Certificate.SharedKeys.v26006, maskMove559), (EN.Certificate.SharedKeys.v28154,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 170), mark78, mark170, template459, [
       (EN.Certificate.SharedKeys.v26007, maskMove559), (EN.Certificate.SharedKeys.v28155,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 171), mark78, mark171, template459, [
       (EN.Certificate.SharedKeys.v26000, maskMove559), (EN.Certificate.SharedKeys.v28160,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 172), mark78, mark172, template459, [
       (EN.Certificate.SharedKeys.v26009, maskMove559), (EN.Certificate.SharedKeys.v28157,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 173), mark78, mark173, template459, [
       (EN.Certificate.SharedKeys.v26011, maskMove559), (EN.Certificate.SharedKeys.v28158,
       maskMove1244)]⟩,
     ⟨(blockIndex 78), (blockIndex 174), mark78, mark174, template460, [
       (EN.Certificate.SharedKeys.v26546, maskMove561), (EN.Certificate.SharedKeys.v28203,
       maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 175), mark78, mark175, template460, [
       (EN.Certificate.SharedKeys.v26576, maskMove561), (EN.Certificate.SharedKeys.v28220,
       maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 176), mark78, mark176, template460, [
       (EN.Certificate.SharedKeys.v26578, maskMove561), (EN.Certificate.SharedKeys.v28221,
       maskMove1246)]⟩] (by checked_rfl)

end Representatives9760

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9792


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 177), mark78, mark177, template460, [
      (EN.Certificate.SharedKeys.v26570, maskMove561), (EN.Certificate.SharedKeys.v28193,
      maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 178), mark78, mark178, template460, [
       (EN.Certificate.SharedKeys.v26563, maskMove561), (EN.Certificate.SharedKeys.v28226,
       maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 179), mark78, mark179, template460, [
       (EN.Certificate.SharedKeys.v26579, maskMove561), (EN.Certificate.SharedKeys.v28223,
       maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 180), mark78, mark180, template460, [
       (EN.Certificate.SharedKeys.v26580, maskMove561), (EN.Certificate.SharedKeys.v28224,
       maskMove1246)]⟩,
     ⟨(blockIndex 78), (blockIndex 181), mark78, mark181, template461, [
       (EN.Certificate.SharedKeys.v26110, maskMove574), (EN.Certificate.SharedKeys.v28921,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 182), mark78, mark182, template461, [
       (EN.Certificate.SharedKeys.v26140, maskMove574), (EN.Certificate.SharedKeys.v28939,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 183), mark78, mark183, template461, [
       (EN.Certificate.SharedKeys.v26141, maskMove574), (EN.Certificate.SharedKeys.v28940,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 184), mark78, mark184, template461, [
       (EN.Certificate.SharedKeys.v26134, maskMove574), (EN.Certificate.SharedKeys.v28944,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 185), mark78, mark185, template461, [
       (EN.Certificate.SharedKeys.v26119, maskMove574), (EN.Certificate.SharedKeys.v28925,
       maskMove1259)]⟩,
     ⟨(blockIndex 78), (blockIndex 186), mark78, mark186, template461, [
       (EN.Certificate.SharedKeys.v26143, maskMove574), (EN.Certificate.SharedKeys.v28941,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 187), mark78, mark187, template461, [
       (EN.Certificate.SharedKeys.v26145, maskMove574), (EN.Certificate.SharedKeys.v28942,
       maskMove1258)]⟩,
     ⟨(blockIndex 78), (blockIndex 188), mark78, mark188, template462, [
       (EN.Certificate.SharedKeys.v26657, maskMove577), (EN.Certificate.SharedKeys.v28967,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 189), mark78, mark189, template462, [
       (EN.Certificate.SharedKeys.v26697, maskMove577), (EN.Certificate.SharedKeys.v28985,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 190), mark78, mark190, template462, [
       (EN.Certificate.SharedKeys.v26699, maskMove577), (EN.Certificate.SharedKeys.v28986,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 191), mark78, mark191, template462, [
       (EN.Certificate.SharedKeys.v26691, maskMove577), (EN.Certificate.SharedKeys.v28960,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 192), mark78, mark192, template462, [
       (EN.Certificate.SharedKeys.v26684, maskMove577), (EN.Certificate.SharedKeys.v28990,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 193), mark78, mark193, template462, [
       (EN.Certificate.SharedKeys.v26667, maskMove577), (EN.Certificate.SharedKeys.v28971,
       maskMove1262)]⟩,
     ⟨(blockIndex 78), (blockIndex 194), mark78, mark194, template462, [
       (EN.Certificate.SharedKeys.v26700, maskMove577), (EN.Certificate.SharedKeys.v28987,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 195), mark78, mark195, template462, [
       (EN.Certificate.SharedKeys.v26701, maskMove577), (EN.Certificate.SharedKeys.v28988,
       maskMove1261)]⟩,
     ⟨(blockIndex 78), (blockIndex 196), mark78, mark196, template463, [
       (EN.Certificate.SharedKeys.v29111, maskMove613), (EN.Certificate.SharedKeys.v29387,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 197), mark78, mark197, template463, [
       (EN.Certificate.SharedKeys.v29122, maskMove613), (EN.Certificate.SharedKeys.v29398,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 198), mark78, mark198, template463, [
       (EN.Certificate.SharedKeys.v29123, maskMove613), (EN.Certificate.SharedKeys.v29399,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 199), mark78, mark199, template463, [
       (EN.Certificate.SharedKeys.v29125, maskMove613), (EN.Certificate.SharedKeys.v29401,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 200), mark78, mark200, template463, [
       (EN.Certificate.SharedKeys.v29096, maskMove613), (EN.Certificate.SharedKeys.v29372,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 201), mark78, mark201, template463, [
       (EN.Certificate.SharedKeys.v29087, maskMove613), (EN.Certificate.SharedKeys.v29363,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 202), mark78, mark202, template463, [
       (EN.Certificate.SharedKeys.v29104, maskMove613), (EN.Certificate.SharedKeys.v29380,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 203), mark78, mark203, template464, [
       (EN.Certificate.SharedKeys.v29177, maskMove615), (EN.Certificate.SharedKeys.v29465,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 204), mark78, mark204, template464, [
       (EN.Certificate.SharedKeys.v29188, maskMove615), (EN.Certificate.SharedKeys.v29476,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 205), mark78, mark205, template464, [
       (EN.Certificate.SharedKeys.v29189, maskMove615), (EN.Certificate.SharedKeys.v29477,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 206), mark78, mark206, template464, [
       (EN.Certificate.SharedKeys.v29143, maskMove615), (EN.Certificate.SharedKeys.v29420,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 207), mark78, mark207, template464, [
       (EN.Certificate.SharedKeys.v29191, maskMove615), (EN.Certificate.SharedKeys.v29479,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 208), mark78, mark208, template464, [
       (EN.Certificate.SharedKeys.v29162, maskMove615), (EN.Certificate.SharedKeys.v29450,
       maskMove1295)]⟩] (by checked_rfl)

end Representatives9792

namespace Representatives9824


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 209), mark78, mark209, template464, [
      (EN.Certificate.SharedKeys.v29153, maskMove615), (EN.Certificate.SharedKeys.v29441,
      maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 210), mark78, mark210, template464, [
       (EN.Certificate.SharedKeys.v29170, maskMove615), (EN.Certificate.SharedKeys.v29458,
       maskMove1295)]⟩,
     ⟨(blockIndex 78), (blockIndex 211), mark78, mark211, template465, [
       (EN.Certificate.SharedKeys.v29243, maskMove624), (EN.Certificate.SharedKeys.v29543,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 212), mark78, mark212, template465, [
       (EN.Certificate.SharedKeys.v29254, maskMove624), (EN.Certificate.SharedKeys.v29554,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 213), mark78, mark213, template465, [
       (EN.Certificate.SharedKeys.v29255, maskMove624), (EN.Certificate.SharedKeys.v29555,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 214), mark78, mark214, template465, [
       (EN.Certificate.SharedKeys.v29257, maskMove624), (EN.Certificate.SharedKeys.v29557,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 215), mark78, mark215, template465, [
       (EN.Certificate.SharedKeys.v29209, maskMove624), (EN.Certificate.SharedKeys.v29498,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 216), mark78, mark216, template465, [
       (EN.Certificate.SharedKeys.v29228, maskMove624), (EN.Certificate.SharedKeys.v29528,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 217), mark78, mark217, template465, [
       (EN.Certificate.SharedKeys.v29219, maskMove624), (EN.Certificate.SharedKeys.v29519,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 218), mark78, mark218, template465, [
       (EN.Certificate.SharedKeys.v29236, maskMove624), (EN.Certificate.SharedKeys.v29536,
       maskMove1305)]⟩,
     ⟨(blockIndex 78), (blockIndex 219), mark78, mark219, template466, [
       (EN.Certificate.SharedKeys.v29321, maskMove626), (EN.Certificate.SharedKeys.v29634,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 220), mark78, mark220, template466, [
       (EN.Certificate.SharedKeys.v29332, maskMove626), (EN.Certificate.SharedKeys.v29645,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 221), mark78, mark221, template466, [
       (EN.Certificate.SharedKeys.v29333, maskMove626), (EN.Certificate.SharedKeys.v29646,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 222), mark78, mark222, template466, [
       (EN.Certificate.SharedKeys.v29276, maskMove626), (EN.Certificate.SharedKeys.v29577,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 223), mark78, mark223, template466, [
       (EN.Certificate.SharedKeys.v29335, maskMove626), (EN.Certificate.SharedKeys.v29648,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 224), mark78, mark224, template466, [
       (EN.Certificate.SharedKeys.v29287, maskMove626), (EN.Certificate.SharedKeys.v29589,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 225), mark78, mark225, template466, [
       (EN.Certificate.SharedKeys.v29306, maskMove626), (EN.Certificate.SharedKeys.v29619,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 226), mark78, mark226, template466, [
       (EN.Certificate.SharedKeys.v29297, maskMove626), (EN.Certificate.SharedKeys.v29610,
       maskMove1308)]⟩,
     ⟨(blockIndex 78), (blockIndex 227), mark78, mark227, template466, [
       (EN.Certificate.SharedKeys.v29314, maskMove626), (EN.Certificate.SharedKeys.v29627,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template449, [
       (EN.Certificate.SharedKeys.v18907, maskMove272), (EN.Certificate.SharedKeys.v22636,
       maskMove926)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), mark79, mark80, template449, [
       (EN.Certificate.SharedKeys.v18901, maskMove273), (EN.Certificate.SharedKeys.v22623,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), mark79, mark81, template449, [
       (EN.Certificate.SharedKeys.v18909, maskMove272), (EN.Certificate.SharedKeys.v22638,
       maskMove926)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), mark79, mark82, template449, [
       (EN.Certificate.SharedKeys.v18908, maskMove273), (EN.Certificate.SharedKeys.v22637,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template449, [
       (EN.Certificate.SharedKeys.v18910, maskMove273), (EN.Certificate.SharedKeys.v22640,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 84), mark79, mark84, template450, [
       (EN.Certificate.SharedKeys.v25671, maskMove281), (EN.Certificate.SharedKeys.v26173,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), mark79, mark85, template450, [
       (EN.Certificate.SharedKeys.v25671, maskMove282), (EN.Certificate.SharedKeys.v26181,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 86), mark79, mark86, template450, [
       (EN.Certificate.SharedKeys.v25682, maskMove281), (EN.Certificate.SharedKeys.v26188,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 87), mark79, mark87, template450, [
       (EN.Certificate.SharedKeys.v25684, maskMove281), (EN.Certificate.SharedKeys.v26194,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template450, [
       (EN.Certificate.SharedKeys.v25685, maskMove281), (EN.Certificate.SharedKeys.v26190,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 89), mark79, mark89, template450, [
       (EN.Certificate.SharedKeys.v25684, maskMove282), (EN.Certificate.SharedKeys.v26191,
       maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 90), mark79, mark90, template451, [
       (EN.Certificate.SharedKeys.v25699, maskMove285), (EN.Certificate.SharedKeys.v26239,
       maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 91), mark79, mark91, template451, [
       (EN.Certificate.SharedKeys.v25707, maskMove285), (EN.Certificate.SharedKeys.v26247,
       maskMove937)]⟩] (by checked_rfl)

end Representatives9824

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9856


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 92), mark79, mark92, template451, [
      (EN.Certificate.SharedKeys.v25713, maskMove285), (EN.Certificate.SharedKeys.v26254,
      maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 93), mark79, mark93, template451, [
       (EN.Certificate.SharedKeys.v25699, maskMove286), (EN.Certificate.SharedKeys.v26220,
       maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 94), mark79, mark94, template451, [
       (EN.Certificate.SharedKeys.v25715, maskMove285), (EN.Certificate.SharedKeys.v26260,
       maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 95), mark79, mark95, template451, [
       (EN.Certificate.SharedKeys.v25715, maskMove286), (EN.Certificate.SharedKeys.v26256,
       maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 96), mark79, mark96, template451, [
       (EN.Certificate.SharedKeys.v25714, maskMove286), (EN.Certificate.SharedKeys.v26257,
       maskMove937)]⟩,
     ⟨(blockIndex 79), (blockIndex 97), mark79, mark97, template452, [
       (EN.Certificate.SharedKeys.v25868, maskMove293), (EN.Certificate.SharedKeys.v26842,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 98), mark79, mark98, template452, [
       (EN.Certificate.SharedKeys.v25877, maskMove293), (EN.Certificate.SharedKeys.v26861,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 99), mark79, mark99, template452, [
       (EN.Certificate.SharedKeys.v25892, maskMove293), (EN.Certificate.SharedKeys.v26869,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 100), mark79, mark100, template452, [
       (EN.Certificate.SharedKeys.v25895, maskMove293), (EN.Certificate.SharedKeys.v26875,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 101), mark79, mark101, template452, [
       (EN.Certificate.SharedKeys.v25893, maskMove293), (EN.Certificate.SharedKeys.v26870,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 102), mark79, mark102, template452, [
       (EN.Certificate.SharedKeys.v25897, maskMove293), (EN.Certificate.SharedKeys.v26873,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 103), mark79, mark103, template452, [
       (EN.Certificate.SharedKeys.v25896, maskMove293), (EN.Certificate.SharedKeys.v26872,
       maskMove947)]⟩,
     ⟨(blockIndex 79), (blockIndex 104), mark79, mark104, template453, [
       (EN.Certificate.SharedKeys.v25924, maskMove295), (EN.Certificate.SharedKeys.v26920,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 105), mark79, mark105, template453, [
       (EN.Certificate.SharedKeys.v25933, maskMove295), (EN.Certificate.SharedKeys.v26939,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 106), mark79, mark106, template453, [
       (EN.Certificate.SharedKeys.v25940, maskMove295), (EN.Certificate.SharedKeys.v26947,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 107), mark79, mark107, template453, [
       (EN.Certificate.SharedKeys.v25924, maskMove296), (EN.Certificate.SharedKeys.v26909,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 108), mark79, mark108, template453, [
       (EN.Certificate.SharedKeys.v25943, maskMove295), (EN.Certificate.SharedKeys.v26953,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 109), mark79, mark109, template453, [
       (EN.Certificate.SharedKeys.v25941, maskMove295), (EN.Certificate.SharedKeys.v26948,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 110), mark79, mark110, template453, [
       (EN.Certificate.SharedKeys.v25943, maskMove296), (EN.Certificate.SharedKeys.v26951,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 111), mark79, mark111, template453, [
       (EN.Certificate.SharedKeys.v25942, maskMove296), (EN.Certificate.SharedKeys.v26950,
       maskMove949)]⟩,
     ⟨(blockIndex 79), (blockIndex 134), mark79, mark134, template454, [
       (EN.Certificate.SharedKeys.v24263, maskMove411), (EN.Certificate.SharedKeys.v26489,
       maskMove1042)]⟩,
     ⟨(blockIndex 79), (blockIndex 136), mark79, mark136, template454, [
       (EN.Certificate.SharedKeys.v24259, maskMove410), (EN.Certificate.SharedKeys.v26484,
       maskMove1041)]⟩,
     ⟨(blockIndex 79), (blockIndex 137), mark79, mark137, template454, [
       (EN.Certificate.SharedKeys.v24254, maskMove411), (EN.Certificate.SharedKeys.v26478,
       maskMove1042)]⟩,
     ⟨(blockIndex 79), (blockIndex 138), mark79, mark138, template454, [
       (EN.Certificate.SharedKeys.v24249, maskMove410), (EN.Certificate.SharedKeys.v26472,
       maskMove1041)]⟩,
     ⟨(blockIndex 79), (blockIndex 139), mark79, mark139, template454, [
       (EN.Certificate.SharedKeys.v24265, maskMove411), (EN.Certificate.SharedKeys.v26492,
       maskMove1042)]⟩,
     ⟨(blockIndex 79), (blockIndex 140), mark79, mark140, template455, [
       (EN.Certificate.SharedKeys.v27521, maskMove423), (EN.Certificate.SharedKeys.v27825,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 141), mark79, mark141, template455, [
       (EN.Certificate.SharedKeys.v27528, maskMove423), (EN.Certificate.SharedKeys.v27833,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 142), mark79, mark142, template455, [
       (EN.Certificate.SharedKeys.v27534, maskMove423), (EN.Certificate.SharedKeys.v27840,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), mark79, mark143, template455, [
       (EN.Certificate.SharedKeys.v27539, maskMove423), (EN.Certificate.SharedKeys.v27846,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), mark79, mark144, template455, [
       (EN.Certificate.SharedKeys.v27535, maskMove423), (EN.Certificate.SharedKeys.v27842,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), mark79, mark145, template455, [
       (EN.Certificate.SharedKeys.v27536, maskMove423), (EN.Certificate.SharedKeys.v27843,
       maskMove1055)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), mark79, mark146, template456, [
       (EN.Certificate.SharedKeys.v27576, maskMove425), (EN.Certificate.SharedKeys.v27891,
       maskMove1058)]⟩] (by checked_rfl)

end Representatives9856

namespace Representatives9888


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 147), mark79, mark147, template456, [
      (EN.Certificate.SharedKeys.v27583, maskMove425), (EN.Certificate.SharedKeys.v27899,
      maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), mark79, mark148, template456, [
       (EN.Certificate.SharedKeys.v27589, maskMove425), (EN.Certificate.SharedKeys.v27906,
       maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), mark79, mark149, template456, [
       (EN.Certificate.SharedKeys.v27559, maskMove425), (EN.Certificate.SharedKeys.v27872,
       maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), mark79, mark150, template456, [
       (EN.Certificate.SharedKeys.v27594, maskMove425), (EN.Certificate.SharedKeys.v27912,
       maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 151), mark79, mark151, template456, [
       (EN.Certificate.SharedKeys.v27590, maskMove425), (EN.Certificate.SharedKeys.v27908,
       maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 152), mark79, mark152, template456, [
       (EN.Certificate.SharedKeys.v27591, maskMove425), (EN.Certificate.SharedKeys.v27909,
       maskMove1058)]⟩,
     ⟨(blockIndex 79), (blockIndex 153), mark79, mark153, template457, [
       (EN.Certificate.SharedKeys.v28324, maskMove433), (EN.Certificate.SharedKeys.v29016,
       maskMove1066)]⟩,
     ⟨(blockIndex 79), (blockIndex 154), mark79, mark154, template457, [
       (EN.Certificate.SharedKeys.v28332, maskMove433), (EN.Certificate.SharedKeys.v29024,
       maskMove1066)]⟩,
     ⟨(blockIndex 79), (blockIndex 155), mark79, mark155, template457, [
       (EN.Certificate.SharedKeys.v28339, maskMove433), (EN.Certificate.SharedKeys.v29030,
       maskMove1066)]⟩,
     ⟨(blockIndex 79), (blockIndex 156), mark79, mark156, template457, [
       (EN.Certificate.SharedKeys.v28345, maskMove433), (EN.Certificate.SharedKeys.v29034,
       maskMove1066)]⟩,
     ⟨(blockIndex 79), (blockIndex 157), mark79, mark157, template457, [
       (EN.Certificate.SharedKeys.v28340, maskMove433), (EN.Certificate.SharedKeys.v29010,
       maskMove1067)]⟩,
     ⟨(blockIndex 79), (blockIndex 158), mark79, mark158, template457, [
       (EN.Certificate.SharedKeys.v28341, maskMove433), (EN.Certificate.SharedKeys.v29026,
       maskMove1067)]⟩,
     ⟨(blockIndex 79), (blockIndex 159), mark79, mark159, template457, [
       (EN.Certificate.SharedKeys.v28342, maskMove433), (EN.Certificate.SharedKeys.v29031,
       maskMove1066)]⟩,
     ⟨(blockIndex 79), (blockIndex 160), mark79, mark160, template458, [
       (EN.Certificate.SharedKeys.v28390, maskMove436), (EN.Certificate.SharedKeys.v29059,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), mark79, mark161, template458, [
       (EN.Certificate.SharedKeys.v28398, maskMove436), (EN.Certificate.SharedKeys.v29067,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 162), mark79, mark162, template458, [
       (EN.Certificate.SharedKeys.v28405, maskMove436), (EN.Certificate.SharedKeys.v29073,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), mark79, mark163, template458, [
       (EN.Certificate.SharedKeys.v28371, maskMove436), (EN.Certificate.SharedKeys.v29043,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), mark79, mark164, template458, [
       (EN.Certificate.SharedKeys.v28411, maskMove436), (EN.Certificate.SharedKeys.v29077,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), mark79, mark165, template458, [
       (EN.Certificate.SharedKeys.v28406, maskMove436), (EN.Certificate.SharedKeys.v29053,
       maskMove1070)]⟩,
     ⟨(blockIndex 79), (blockIndex 166), mark79, mark166, template458, [
       (EN.Certificate.SharedKeys.v28407, maskMove436), (EN.Certificate.SharedKeys.v29069,
       maskMove1070)]⟩,
     ⟨(blockIndex 79), (blockIndex 167), mark79, mark167, template458, [
       (EN.Certificate.SharedKeys.v28408, maskMove436), (EN.Certificate.SharedKeys.v29074,
       maskMove1069)]⟩,
     ⟨(blockIndex 79), (blockIndex 168), mark79, mark168, template459, [
       (EN.Certificate.SharedKeys.v25986, maskMove559), (EN.Certificate.SharedKeys.v28138,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 169), mark79, mark169, template459, [
       (EN.Certificate.SharedKeys.v26007, maskMove559), (EN.Certificate.SharedKeys.v28155,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), mark79, mark170, template459, [
       (EN.Certificate.SharedKeys.v26012, maskMove559), (EN.Certificate.SharedKeys.v28162,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), mark79, mark171, template459, [
       (EN.Certificate.SharedKeys.v26001, maskMove559), (EN.Certificate.SharedKeys.v28167,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 172), mark79, mark172, template459, [
       (EN.Certificate.SharedKeys.v26014, maskMove559), (EN.Certificate.SharedKeys.v28164,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 173), mark79, mark173, template459, [
       (EN.Certificate.SharedKeys.v26016, maskMove559), (EN.Certificate.SharedKeys.v28165,
       maskMove1244)]⟩,
     ⟨(blockIndex 79), (blockIndex 174), mark79, mark174, template460, [
       (EN.Certificate.SharedKeys.v26548, maskMove561), (EN.Certificate.SharedKeys.v28204,
       maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 175), mark79, mark175, template460, [
       (EN.Certificate.SharedKeys.v26578, maskMove561), (EN.Certificate.SharedKeys.v28221,
       maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 176), mark79, mark176, template460, [
       (EN.Certificate.SharedKeys.v26587, maskMove561), (EN.Certificate.SharedKeys.v28228,
       maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 177), mark79, mark177, template460, [
       (EN.Certificate.SharedKeys.v26572, maskMove561), (EN.Certificate.SharedKeys.v28194,
       maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 178), mark79, mark178, template460, [
       (EN.Certificate.SharedKeys.v26565, maskMove561), (EN.Certificate.SharedKeys.v28233,
       maskMove1246)]⟩] (by checked_rfl)

end Representatives9888

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9920


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 179), mark79, mark179, template460, [
      (EN.Certificate.SharedKeys.v26588, maskMove561), (EN.Certificate.SharedKeys.v28230,
      maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 180), mark79, mark180, template460, [
       (EN.Certificate.SharedKeys.v26589, maskMove561), (EN.Certificate.SharedKeys.v28231,
       maskMove1246)]⟩,
     ⟨(blockIndex 79), (blockIndex 181), mark79, mark181, template461, [
       (EN.Certificate.SharedKeys.v26111, maskMove574), (EN.Certificate.SharedKeys.v28922,
       maskMove1258)]⟩,
     ⟨(blockIndex 79), (blockIndex 182), mark79, mark182, template461, [
       (EN.Certificate.SharedKeys.v26141, maskMove574), (EN.Certificate.SharedKeys.v28940,
       maskMove1258)]⟩,
     ⟨(blockIndex 79), (blockIndex 183), mark79, mark183, template461, [
       (EN.Certificate.SharedKeys.v26146, maskMove574), (EN.Certificate.SharedKeys.v28946,
       maskMove1258)]⟩,
     ⟨(blockIndex 79), (blockIndex 184), mark79, mark184, template461, [
       (EN.Certificate.SharedKeys.v26135, maskMove574), (EN.Certificate.SharedKeys.v28949,
       maskMove1258)]⟩,
     ⟨(blockIndex 79), (blockIndex 185), mark79, mark185, template461, [
       (EN.Certificate.SharedKeys.v26120, maskMove574), (EN.Certificate.SharedKeys.v28926,
       maskMove1259)]⟩,
     ⟨(blockIndex 79), (blockIndex 186), mark79, mark186, template461, [
       (EN.Certificate.SharedKeys.v26148, maskMove574), (EN.Certificate.SharedKeys.v28942,
       maskMove1259)]⟩,
     ⟨(blockIndex 79), (blockIndex 187), mark79, mark187, template461, [
       (EN.Certificate.SharedKeys.v26150, maskMove574), (EN.Certificate.SharedKeys.v28947,
       maskMove1258)]⟩,
     ⟨(blockIndex 79), (blockIndex 188), mark79, mark188, template462, [
       (EN.Certificate.SharedKeys.v26659, maskMove577), (EN.Certificate.SharedKeys.v28968,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 189), mark79, mark189, template462, [
       (EN.Certificate.SharedKeys.v26699, maskMove577), (EN.Certificate.SharedKeys.v28986,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 190), mark79, mark190, template462, [
       (EN.Certificate.SharedKeys.v26708, maskMove577), (EN.Certificate.SharedKeys.v28992,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 191), mark79, mark191, template462, [
       (EN.Certificate.SharedKeys.v26693, maskMove577), (EN.Certificate.SharedKeys.v28961,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 192), mark79, mark192, template462, [
       (EN.Certificate.SharedKeys.v26686, maskMove577), (EN.Certificate.SharedKeys.v28995,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 193), mark79, mark193, template462, [
       (EN.Certificate.SharedKeys.v26669, maskMove577), (EN.Certificate.SharedKeys.v28972,
       maskMove1262)]⟩,
     ⟨(blockIndex 79), (blockIndex 194), mark79, mark194, template462, [
       (EN.Certificate.SharedKeys.v26709, maskMove577), (EN.Certificate.SharedKeys.v28988,
       maskMove1262)]⟩,
     ⟨(blockIndex 79), (blockIndex 195), mark79, mark195, template462, [
       (EN.Certificate.SharedKeys.v26710, maskMove577), (EN.Certificate.SharedKeys.v28993,
       maskMove1261)]⟩,
     ⟨(blockIndex 79), (blockIndex 196), mark79, mark196, template463, [
       (EN.Certificate.SharedKeys.v29112, maskMove613), (EN.Certificate.SharedKeys.v29388,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 197), mark79, mark197, template463, [
       (EN.Certificate.SharedKeys.v29123, maskMove613), (EN.Certificate.SharedKeys.v29399,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 198), mark79, mark198, template463, [
       (EN.Certificate.SharedKeys.v29127, maskMove613), (EN.Certificate.SharedKeys.v29403,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 199), mark79, mark199, template463, [
       (EN.Certificate.SharedKeys.v29129, maskMove613), (EN.Certificate.SharedKeys.v29405,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 200), mark79, mark200, template463, [
       (EN.Certificate.SharedKeys.v29097, maskMove613), (EN.Certificate.SharedKeys.v29373,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 201), mark79, mark201, template463, [
       (EN.Certificate.SharedKeys.v29088, maskMove613), (EN.Certificate.SharedKeys.v29364,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 202), mark79, mark202, template463, [
       (EN.Certificate.SharedKeys.v29105, maskMove613), (EN.Certificate.SharedKeys.v29381,
       maskMove1293)]⟩,
     ⟨(blockIndex 79), (blockIndex 203), mark79, mark203, template464, [
       (EN.Certificate.SharedKeys.v29178, maskMove615), (EN.Certificate.SharedKeys.v29466,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 204), mark79, mark204, template464, [
       (EN.Certificate.SharedKeys.v29189, maskMove615), (EN.Certificate.SharedKeys.v29477,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 205), mark79, mark205, template464, [
       (EN.Certificate.SharedKeys.v29193, maskMove615), (EN.Certificate.SharedKeys.v29481,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 206), mark79, mark206, template464, [
       (EN.Certificate.SharedKeys.v29144, maskMove615), (EN.Certificate.SharedKeys.v29421,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 207), mark79, mark207, template464, [
       (EN.Certificate.SharedKeys.v29195, maskMove615), (EN.Certificate.SharedKeys.v29483,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 208), mark79, mark208, template464, [
       (EN.Certificate.SharedKeys.v29163, maskMove615), (EN.Certificate.SharedKeys.v29451,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 209), mark79, mark209, template464, [
       (EN.Certificate.SharedKeys.v29154, maskMove615), (EN.Certificate.SharedKeys.v29442,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 210), mark79, mark210, template464, [
       (EN.Certificate.SharedKeys.v29171, maskMove615), (EN.Certificate.SharedKeys.v29459,
       maskMove1295)]⟩] (by checked_rfl)

end Representatives9920

namespace Representatives9952


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 211), mark79, mark211, template465, [
      (EN.Certificate.SharedKeys.v29244, maskMove624), (EN.Certificate.SharedKeys.v29544,
      maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 212), mark79, mark212, template465, [
       (EN.Certificate.SharedKeys.v29255, maskMove624), (EN.Certificate.SharedKeys.v29555,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 213), mark79, mark213, template465, [
       (EN.Certificate.SharedKeys.v29259, maskMove624), (EN.Certificate.SharedKeys.v29559,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 214), mark79, mark214, template465, [
       (EN.Certificate.SharedKeys.v29261, maskMove624), (EN.Certificate.SharedKeys.v29561,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 215), mark79, mark215, template465, [
       (EN.Certificate.SharedKeys.v29210, maskMove624), (EN.Certificate.SharedKeys.v29499,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 216), mark79, mark216, template465, [
       (EN.Certificate.SharedKeys.v29229, maskMove624), (EN.Certificate.SharedKeys.v29529,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 217), mark79, mark217, template465, [
       (EN.Certificate.SharedKeys.v29220, maskMove624), (EN.Certificate.SharedKeys.v29520,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 218), mark79, mark218, template465, [
       (EN.Certificate.SharedKeys.v29237, maskMove624), (EN.Certificate.SharedKeys.v29537,
       maskMove1305)]⟩,
     ⟨(blockIndex 79), (blockIndex 219), mark79, mark219, template466, [
       (EN.Certificate.SharedKeys.v29322, maskMove626), (EN.Certificate.SharedKeys.v29635,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 220), mark79, mark220, template466, [
       (EN.Certificate.SharedKeys.v29333, maskMove626), (EN.Certificate.SharedKeys.v29646,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 221), mark79, mark221, template466, [
       (EN.Certificate.SharedKeys.v29337, maskMove626), (EN.Certificate.SharedKeys.v29650,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 222), mark79, mark222, template466, [
       (EN.Certificate.SharedKeys.v29277, maskMove626), (EN.Certificate.SharedKeys.v29578,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 223), mark79, mark223, template466, [
       (EN.Certificate.SharedKeys.v29339, maskMove626), (EN.Certificate.SharedKeys.v29652,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 224), mark79, mark224, template466, [
       (EN.Certificate.SharedKeys.v29288, maskMove626), (EN.Certificate.SharedKeys.v29590,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 225), mark79, mark225, template466, [
       (EN.Certificate.SharedKeys.v29307, maskMove626), (EN.Certificate.SharedKeys.v29620,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 226), mark79, mark226, template466, [
       (EN.Certificate.SharedKeys.v29298, maskMove626), (EN.Certificate.SharedKeys.v29611,
       maskMove1308)]⟩,
     ⟨(blockIndex 79), (blockIndex 227), mark79, mark227, template466, [
       (EN.Certificate.SharedKeys.v29315, maskMove626), (EN.Certificate.SharedKeys.v29628,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 80), mark80, mark80, template449, [
       (EN.Certificate.SharedKeys.v18900, maskMove272), (EN.Certificate.SharedKeys.v22621,
       maskMove926)]⟩,
     ⟨(blockIndex 80), (blockIndex 81), mark80, mark81, template449, [
       (EN.Certificate.SharedKeys.v18904, maskMove272), (EN.Certificate.SharedKeys.v22626,
       maskMove926)]⟩,
     ⟨(blockIndex 80), (blockIndex 82), mark80, mark82, template449, [
       (EN.Certificate.SharedKeys.v18903, maskMove272), (EN.Certificate.SharedKeys.v22625,
       maskMove926)]⟩,
     ⟨(blockIndex 80), (blockIndex 83), mark80, mark83, template449, [
       (EN.Certificate.SharedKeys.v18906, maskMove272), (EN.Certificate.SharedKeys.v22629,
       maskMove926)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), mark80, mark84, template450, [
       (EN.Certificate.SharedKeys.v25670, maskMove281), (EN.Certificate.SharedKeys.v26162,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), mark80, mark85, template450, [
       (EN.Certificate.SharedKeys.v25670, maskMove282), (EN.Certificate.SharedKeys.v26163,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 86), mark80, mark86, template450, [
       (EN.Certificate.SharedKeys.v25678, maskMove281), (EN.Certificate.SharedKeys.v26164,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), mark80, mark87, template450, [
       (EN.Certificate.SharedKeys.v25680, maskMove281), (EN.Certificate.SharedKeys.v26170,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 88), mark80, mark88, template450, [
       (EN.Certificate.SharedKeys.v25681, maskMove281), (EN.Certificate.SharedKeys.v26166,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 89), mark80, mark89, template450, [
       (EN.Certificate.SharedKeys.v25680, maskMove282), (EN.Certificate.SharedKeys.v26167,
       maskMove935)]⟩,
     ⟨(blockIndex 80), (blockIndex 90), mark80, mark90, template451, [
       (EN.Certificate.SharedKeys.v25698, maskMove285), (EN.Certificate.SharedKeys.v26228,
       maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 91), mark80, mark91, template451, [
       (EN.Certificate.SharedKeys.v25706, maskMove285), (EN.Certificate.SharedKeys.v26229,
       maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 92), mark80, mark92, template451, [
       (EN.Certificate.SharedKeys.v25707, maskMove286), (EN.Certificate.SharedKeys.v26230,
       maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 93), mark80, mark93, template451, [
       (EN.Certificate.SharedKeys.v25697, maskMove286), (EN.Certificate.SharedKeys.v26217,
       maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 94), mark80, mark94, template451, [
       (EN.Certificate.SharedKeys.v25711, maskMove286), (EN.Certificate.SharedKeys.v26236,
       maskMove937)]⟩] (by checked_rfl)

end Representatives9952

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives9984


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 95), mark80, mark95, template451, [
      (EN.Certificate.SharedKeys.v25709, maskMove286), (EN.Certificate.SharedKeys.v26232,
      maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 96), mark80, mark96, template451, [
       (EN.Certificate.SharedKeys.v25708, maskMove286), (EN.Certificate.SharedKeys.v26233,
       maskMove937)]⟩,
     ⟨(blockIndex 80), (blockIndex 97), mark80, mark97, template452, [
       (EN.Certificate.SharedKeys.v25867, maskMove293), (EN.Certificate.SharedKeys.v26840,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 98), mark80, mark98, template452, [
       (EN.Certificate.SharedKeys.v25876, maskMove293), (EN.Certificate.SharedKeys.v26851,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 99), mark80, mark99, template452, [
       (EN.Certificate.SharedKeys.v25885, maskMove293), (EN.Certificate.SharedKeys.v26852,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 100), mark80, mark100, template452, [
       (EN.Certificate.SharedKeys.v25888, maskMove293), (EN.Certificate.SharedKeys.v26858,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 101), mark80, mark101, template452, [
       (EN.Certificate.SharedKeys.v25886, maskMove293), (EN.Certificate.SharedKeys.v26853,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 102), mark80, mark102, template452, [
       (EN.Certificate.SharedKeys.v25890, maskMove293), (EN.Certificate.SharedKeys.v26856,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 103), mark80, mark103, template452, [
       (EN.Certificate.SharedKeys.v25889, maskMove293), (EN.Certificate.SharedKeys.v26855,
       maskMove947)]⟩,
     ⟨(blockIndex 80), (blockIndex 104), mark80, mark104, template453, [
       (EN.Certificate.SharedKeys.v25923, maskMove295), (EN.Certificate.SharedKeys.v26918,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 105), mark80, mark105, template453, [
       (EN.Certificate.SharedKeys.v25932, maskMove295), (EN.Certificate.SharedKeys.v26929,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 106), mark80, mark106, template453, [
       (EN.Certificate.SharedKeys.v25933, maskMove296), (EN.Certificate.SharedKeys.v26930,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 107), mark80, mark107, template453, [
       (EN.Certificate.SharedKeys.v25922, maskMove296), (EN.Certificate.SharedKeys.v26907,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 108), mark80, mark108, template453, [
       (EN.Certificate.SharedKeys.v25938, maskMove296), (EN.Certificate.SharedKeys.v26936,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 109), mark80, mark109, template453, [
       (EN.Certificate.SharedKeys.v25934, maskMove296), (EN.Certificate.SharedKeys.v26931,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 110), mark80, mark110, template453, [
       (EN.Certificate.SharedKeys.v25936, maskMove296), (EN.Certificate.SharedKeys.v26934,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 111), mark80, mark111, template453, [
       (EN.Certificate.SharedKeys.v25935, maskMove296), (EN.Certificate.SharedKeys.v26933,
       maskMove949)]⟩,
     ⟨(blockIndex 80), (blockIndex 136), mark80, mark136, template454, [
       (EN.Certificate.SharedKeys.v24257, maskMove411), (EN.Certificate.SharedKeys.v26482,
       maskMove1042)]⟩,
     ⟨(blockIndex 80), (blockIndex 137), mark80, mark137, template454, [
       (EN.Certificate.SharedKeys.v24253, maskMove411), (EN.Certificate.SharedKeys.v26477,
       maskMove1042)]⟩,
     ⟨(blockIndex 80), (blockIndex 138), mark80, mark138, template454, [
       (EN.Certificate.SharedKeys.v24247, maskMove410), (EN.Certificate.SharedKeys.v26470,
       maskMove1041)]⟩,
     ⟨(blockIndex 80), (blockIndex 139), mark80, mark139, template454, [
       (EN.Certificate.SharedKeys.v24261, maskMove411), (EN.Certificate.SharedKeys.v26487,
       maskMove1042)]⟩,
     ⟨(blockIndex 80), (blockIndex 140), mark80, mark140, template455, [
       (EN.Certificate.SharedKeys.v27511, maskMove423), (EN.Certificate.SharedKeys.v27814,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 141), mark80, mark141, template455, [
       (EN.Certificate.SharedKeys.v27512, maskMove423), (EN.Certificate.SharedKeys.v27815,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 142), mark80, mark142, template455, [
       (EN.Certificate.SharedKeys.v27513, maskMove423), (EN.Certificate.SharedKeys.v27816,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 143), mark80, mark143, template455, [
       (EN.Certificate.SharedKeys.v27518, maskMove423), (EN.Certificate.SharedKeys.v27822,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 144), mark80, mark144, template455, [
       (EN.Certificate.SharedKeys.v27514, maskMove423), (EN.Certificate.SharedKeys.v27818,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 145), mark80, mark145, template455, [
       (EN.Certificate.SharedKeys.v27515, maskMove423), (EN.Certificate.SharedKeys.v27819,
       maskMove1055)]⟩,
     ⟨(blockIndex 80), (blockIndex 146), mark80, mark146, template456, [
       (EN.Certificate.SharedKeys.v27566, maskMove425), (EN.Certificate.SharedKeys.v27880,
       maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 147), mark80, mark147, template456, [
       (EN.Certificate.SharedKeys.v27567, maskMove425), (EN.Certificate.SharedKeys.v27881,
       maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 148), mark80, mark148, template456, [
       (EN.Certificate.SharedKeys.v27568, maskMove425), (EN.Certificate.SharedKeys.v27882,
       maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 149), mark80, mark149, template456, [
       (EN.Certificate.SharedKeys.v27556, maskMove425), (EN.Certificate.SharedKeys.v27869,
       maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 150), mark80, mark150, template456, [
       (EN.Certificate.SharedKeys.v27573, maskMove425), (EN.Certificate.SharedKeys.v27888,
       maskMove1058)]⟩] (by checked_rfl)

end Representatives9984

namespace Representatives10016


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 151), mark80, mark151, template456, [
      (EN.Certificate.SharedKeys.v27569, maskMove425), (EN.Certificate.SharedKeys.v27884,
      maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 152), mark80, mark152, template456, [
       (EN.Certificate.SharedKeys.v27570, maskMove425), (EN.Certificate.SharedKeys.v27885,
       maskMove1058)]⟩,
     ⟨(blockIndex 80), (blockIndex 153), mark80, mark153, template457, [
       (EN.Certificate.SharedKeys.v28313, maskMove433), (EN.Certificate.SharedKeys.v29004,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 154), mark80, mark154, template457, [
       (EN.Certificate.SharedKeys.v28314, maskMove433), (EN.Certificate.SharedKeys.v29005,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 155), mark80, mark155, template457, [
       (EN.Certificate.SharedKeys.v28315, maskMove433), (EN.Certificate.SharedKeys.v29006,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 156), mark80, mark156, template457, [
       (EN.Certificate.SharedKeys.v28321, maskMove433), (EN.Certificate.SharedKeys.v29013,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 157), mark80, mark157, template457, [
       (EN.Certificate.SharedKeys.v28316, maskMove433), (EN.Certificate.SharedKeys.v29008,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 158), mark80, mark158, template457, [
       (EN.Certificate.SharedKeys.v28317, maskMove433), (EN.Certificate.SharedKeys.v29009,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 159), mark80, mark159, template457, [
       (EN.Certificate.SharedKeys.v28318, maskMove433), (EN.Certificate.SharedKeys.v29010,
       maskMove1066)]⟩,
     ⟨(blockIndex 80), (blockIndex 160), mark80, mark160, template458, [
       (EN.Certificate.SharedKeys.v28379, maskMove436), (EN.Certificate.SharedKeys.v29047,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 161), mark80, mark161, template458, [
       (EN.Certificate.SharedKeys.v28380, maskMove436), (EN.Certificate.SharedKeys.v29048,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 162), mark80, mark162, template458, [
       (EN.Certificate.SharedKeys.v28381, maskMove436), (EN.Certificate.SharedKeys.v29049,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 163), mark80, mark163, template458, [
       (EN.Certificate.SharedKeys.v28368, maskMove436), (EN.Certificate.SharedKeys.v29040,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 164), mark80, mark164, template458, [
       (EN.Certificate.SharedKeys.v28387, maskMove436), (EN.Certificate.SharedKeys.v29056,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 165), mark80, mark165, template458, [
       (EN.Certificate.SharedKeys.v28382, maskMove436), (EN.Certificate.SharedKeys.v29051,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 166), mark80, mark166, template458, [
       (EN.Certificate.SharedKeys.v28383, maskMove436), (EN.Certificate.SharedKeys.v29052,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 167), mark80, mark167, template458, [
       (EN.Certificate.SharedKeys.v28384, maskMove436), (EN.Certificate.SharedKeys.v29053,
       maskMove1069)]⟩,
     ⟨(blockIndex 80), (blockIndex 168), mark80, mark168, template459, [
       (EN.Certificate.SharedKeys.v25987, maskMove559), (EN.Certificate.SharedKeys.v28136,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 169), mark80, mark169, template459, [
       (EN.Certificate.SharedKeys.v26008, maskMove559), (EN.Certificate.SharedKeys.v28146,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 170), mark80, mark170, template459, [
       (EN.Certificate.SharedKeys.v26013, maskMove559), (EN.Certificate.SharedKeys.v28147,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 171), mark80, mark171, template459, [
       (EN.Certificate.SharedKeys.v26002, maskMove559), (EN.Certificate.SharedKeys.v28152,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 172), mark80, mark172, template459, [
       (EN.Certificate.SharedKeys.v26018, maskMove559), (EN.Certificate.SharedKeys.v28149,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 173), mark80, mark173, template459, [
       (EN.Certificate.SharedKeys.v26020, maskMove559), (EN.Certificate.SharedKeys.v28150,
       maskMove1244)]⟩,
     ⟨(blockIndex 80), (blockIndex 174), mark80, mark174, template460, [
       (EN.Certificate.SharedKeys.v26547, maskMove561), (EN.Certificate.SharedKeys.v28202,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 175), mark80, mark175, template460, [
       (EN.Certificate.SharedKeys.v26577, maskMove561), (EN.Certificate.SharedKeys.v28212,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 176), mark80, mark176, template460, [
       (EN.Certificate.SharedKeys.v26583, maskMove561), (EN.Certificate.SharedKeys.v28213,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 177), mark80, mark177, template460, [
       (EN.Certificate.SharedKeys.v26571, maskMove561), (EN.Certificate.SharedKeys.v28192,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 178), mark80, mark178, template460, [
       (EN.Certificate.SharedKeys.v26564, maskMove561), (EN.Certificate.SharedKeys.v28218,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 179), mark80, mark179, template460, [
       (EN.Certificate.SharedKeys.v26584, maskMove561), (EN.Certificate.SharedKeys.v28215,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 180), mark80, mark180, template460, [
       (EN.Certificate.SharedKeys.v26585, maskMove561), (EN.Certificate.SharedKeys.v28216,
       maskMove1246)]⟩,
     ⟨(blockIndex 80), (blockIndex 181), mark80, mark181, template461, [
       (EN.Certificate.SharedKeys.v26112, maskMove574), (EN.Certificate.SharedKeys.v28920,
       maskMove1258)]⟩,
     ⟨(blockIndex 80), (blockIndex 182), mark80, mark182, template461, [
       (EN.Certificate.SharedKeys.v26142, maskMove574), (EN.Certificate.SharedKeys.v28931,
       maskMove1258)]⟩] (by checked_rfl)

end Representatives10016

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
