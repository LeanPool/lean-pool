/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block342
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock342MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P069

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock342.B0018 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4608


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 210), ByShape.mark65, ByShape.mark210, ByShape.template188, [
      (EN.Certificate.SharedKeys.v29251,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
      (EN.Certificate.SharedKeys.v38937,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 211), ByShape.mark65, ByShape.mark211, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), ByShape.mark65, ByShape.mark212, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), ByShape.mark65, ByShape.mark213, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), ByShape.mark65, ByShape.mark214, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 215), ByShape.mark65, ByShape.mark215, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), ByShape.mark65, ByShape.mark216, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), ByShape.mark65, ByShape.mark217, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), ByShape.mark65, ByShape.mark218, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 219), ByShape.mark65, ByShape.mark219, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), ByShape.mark65, ByShape.mark220, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), ByShape.mark65, ByShape.mark221, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), ByShape.mark65, ByShape.mark222, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 223), ByShape.mark65, ByShape.mark223, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), ByShape.mark65, ByShape.mark224, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31789,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), ByShape.mark65, ByShape.mark225, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 65), (blockIndex 230), ByShape.mark65, ByShape.mark230, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37037,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 65), (blockIndex 231), ByShape.mark65, ByShape.mark231, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 65), (blockIndex 232), ByShape.mark65, ByShape.mark232, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 65), (blockIndex 233), ByShape.mark65, ByShape.mark233, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove609)]⟩,
     ⟨(blockIndex 65), (blockIndex 234), ByShape.mark65, ByShape.mark234, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 235), ByShape.mark65, ByShape.mark235, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 65), (blockIndex 236), ByShape.mark65, ByShape.mark236, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 237), ByShape.mark65, ByShape.mark237, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 65), (blockIndex 238), ByShape.mark65, ByShape.mark238, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 239), ByShape.mark65, ByShape.mark239, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 240), ByShape.mark65, ByShape.mark240, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 241), ByShape.mark65, ByShape.mark241, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 65), (blockIndex 242), ByShape.mark65, ByShape.mark242, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41165,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 65), (blockIndex 243), ByShape.mark65, ByShape.mark243, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 244), ByShape.mark65, ByShape.mark244, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 245), ByShape.mark65, ByShape.mark245, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4608
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4640


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 246), ByShape.mark65, ByShape.mark246, ByShape.template192, [
      (EN.Certificate.SharedKeys.v37277,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v41251,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 247), ByShape.mark65, ByShape.mark247, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 248), ByShape.mark65, ByShape.mark248, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 249), ByShape.mark65, ByShape.mark249, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 250), ByShape.mark65, ByShape.mark250, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37278,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41216,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 251), ByShape.mark65, ByShape.mark251, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 65), (blockIndex 252), ByShape.mark65, ByShape.mark252, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 253), ByShape.mark65, ByShape.mark253, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 254), ByShape.mark65, ByShape.mark254, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 255), ByShape.mark65, ByShape.mark255, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38984,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 256), ByShape.mark65, ByShape.mark256, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38982,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 257), ByShape.mark65, ByShape.mark257, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38977,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 258), ByShape.mark65, ByShape.mark258, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38967,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 259), ByShape.mark65, ByShape.mark259, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38980,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 260), ByShape.mark65, ByShape.mark260, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38985,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 261), ByShape.mark65, ByShape.mark261, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38986,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 65), (blockIndex 262), ByShape.mark65, ByShape.mark262, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 263), ByShape.mark65, ByShape.mark263, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 264), ByShape.mark65, ByShape.mark264, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 265), ByShape.mark65, ByShape.mark265, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 266), ByShape.mark65, ByShape.mark266, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 267), ByShape.mark65, ByShape.mark267, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 268), ByShape.mark65, ByShape.mark268, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 269), ByShape.mark65, ByShape.mark269, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 270), ByShape.mark65, ByShape.mark270, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 271), ByShape.mark65, ByShape.mark271, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 272), ByShape.mark65, ByShape.mark272, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 273), ByShape.mark65, ByShape.mark273, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39008,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 274), ByShape.mark65, ByShape.mark274, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 275), ByShape.mark65, ByShape.mark275, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39006,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 276), ByShape.mark65, ByShape.mark276, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 277), ByShape.mark65, ByShape.mark277, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38980,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4640
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4672


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 278), ByShape.mark65, ByShape.mark278, ByShape.template195, [
      (EN.Certificate.SharedKeys.v38970,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
      (EN.Certificate.SharedKeys.v41288,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 279), ByShape.mark65, ByShape.mark279, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39010,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 280), ByShape.mark65, ByShape.mark280, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39009,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 281), ByShape.mark65, ByShape.mark281, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 282), ByShape.mark65, ByShape.mark282, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 65), (blockIndex 283), ByShape.mark65, ByShape.mark283, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 284), ByShape.mark65, ByShape.mark284, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 65), (blockIndex 285), ByShape.mark65, ByShape.mark285, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 286), ByShape.mark65, ByShape.mark286, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 287), ByShape.mark65, ByShape.mark287, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 288), ByShape.mark65, ByShape.mark288, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 65), (blockIndex 289), ByShape.mark65, ByShape.mark289, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 65), (blockIndex 290), ByShape.mark65, ByShape.mark290, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 65), (blockIndex 291), ByShape.mark65, ByShape.mark291, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 292), ByShape.mark65, ByShape.mark292, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 65), (blockIndex 293), ByShape.mark65, ByShape.mark293, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 294), ByShape.mark65, ByShape.mark294, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 65), (blockIndex 295), ByShape.mark65, ByShape.mark295, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 296), ByShape.mark65, ByShape.mark296, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 297), ByShape.mark65, ByShape.mark297, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 298), ByShape.mark65, ByShape.mark298, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 299), ByShape.mark65, ByShape.mark299, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 65), (blockIndex 300), ByShape.mark65, ByShape.mark300, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 65), (blockIndex 301), ByShape.mark65, ByShape.mark301, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), ByShape.mark66, ByShape.mark66, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 66), (blockIndex 68), ByShape.mark66, ByShape.mark68, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), ByShape.mark66, ByShape.mark69, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), ByShape.mark66, ByShape.mark70, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), ByShape.mark66, ByShape.mark71, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), ByShape.mark66, ByShape.mark72, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21153,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), ByShape.mark66, ByShape.mark73, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), ByShape.mark66, ByShape.mark74, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4672
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4704


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 75), ByShape.mark66, ByShape.mark75, ByShape.template177, [
      (EN.Certificate.SharedKeys.v21156,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
      (EN.Certificate.SharedKeys.v31501,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), ByShape.mark66, ByShape.mark76, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), ByShape.mark66, ByShape.mark77, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 66), (blockIndex 104), ByShape.mark66, ByShape.mark104, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), ByShape.mark66, ByShape.mark106, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 66), (blockIndex 107), ByShape.mark66, ByShape.mark107, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), ByShape.mark66, ByShape.mark108, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), ByShape.mark66, ByShape.mark109, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), ByShape.mark66, ByShape.mark110, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), ByShape.mark66, ByShape.mark111, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 112), ByShape.mark66, ByShape.mark112, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 113), ByShape.mark66, ByShape.mark113, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 114), ByShape.mark66, ByShape.mark114, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 115), ByShape.mark66, ByShape.mark115, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 66), (blockIndex 116), ByShape.mark66, ByShape.mark116, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 117), ByShape.mark66, ByShape.mark117, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 118), ByShape.mark66, ByShape.mark118, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 119), ByShape.mark66, ByShape.mark119, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 120), ByShape.mark66, ByShape.mark120, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 121), ByShape.mark66, ByShape.mark121, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), ByShape.mark66, ByShape.mark122, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), ByShape.mark66, ByShape.mark123, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), ByShape.mark66, ByShape.mark124, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), ByShape.mark66, ByShape.mark125, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 126), ByShape.mark66, ByShape.mark126, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), ByShape.mark66, ByShape.mark127, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), ByShape.mark66, ByShape.mark128, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 66), (blockIndex 129), ByShape.mark66, ByShape.mark129, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), ByShape.mark66, ByShape.mark130, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), ByShape.mark66, ByShape.mark131, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), ByShape.mark66, ByShape.mark132, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), ByShape.mark66, ByShape.mark133, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4704
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4736


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 134), ByShape.mark66, ByShape.mark134, ByShape.template182, [
      (EN.Certificate.SharedKeys.v29234,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
      (EN.Certificate.SharedKeys.v38922,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), ByShape.mark66, ByShape.mark135, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), ByShape.mark66, ByShape.mark136, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), ByShape.mark66, ByShape.mark137, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), ByShape.mark66, ByShape.mark138, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), ByShape.mark66, ByShape.mark139, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), ByShape.mark66, ByShape.mark140, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), ByShape.mark66, ByShape.mark141, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), ByShape.mark66, ByShape.mark142, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), ByShape.mark66, ByShape.mark143, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), ByShape.mark66, ByShape.mark144, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), ByShape.mark66, ByShape.mark145, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), ByShape.mark66, ByShape.mark146, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31795,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), ByShape.mark66, ByShape.mark147, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), ByShape.mark66, ByShape.mark148, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), ByShape.mark66, ByShape.mark149, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), ByShape.mark66, ByShape.mark150, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), ByShape.mark66, ByShape.mark151, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 66), (blockIndex 173), ByShape.mark66, ByShape.mark173, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 174), ByShape.mark66, ByShape.mark174, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 175), ByShape.mark66, ByShape.mark175, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 176), ByShape.mark66, ByShape.mark176, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 177), ByShape.mark66, ByShape.mark177, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 178), ByShape.mark66, ByShape.mark178, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28332,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 179), ByShape.mark66, ByShape.mark179, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 180), ByShape.mark66, ByShape.mark180, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 66), (blockIndex 181), ByShape.mark66, ByShape.mark181, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31678,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 182), ByShape.mark66, ByShape.mark182, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31657,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 183), ByShape.mark66, ByShape.mark183, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 184), ByShape.mark66, ByShape.mark184, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 185), ByShape.mark66, ByShape.mark185, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 66), (blockIndex 186), ByShape.mark66, ByShape.mark186, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4736
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4768


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 187), ByShape.mark66, ByShape.mark187, ByShape.template185, [
      (EN.Certificate.SharedKeys.v31693,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
      (EN.Certificate.SharedKeys.v38438,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 188), ByShape.mark66, ByShape.mark188, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31672,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 189), ByShape.mark66, ByShape.mark189, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 197), ByShape.mark66, ByShape.mark197, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove570)]⟩,
     ⟨(blockIndex 66), (blockIndex 198), ByShape.mark66, ByShape.mark198, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 199), ByShape.mark66, ByShape.mark199, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 200), ByShape.mark66, ByShape.mark200, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 201), ByShape.mark66, ByShape.mark201, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 202), ByShape.mark66, ByShape.mark202, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 203), ByShape.mark66, ByShape.mark203, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 204), ByShape.mark66, ByShape.mark204, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 205), ByShape.mark66, ByShape.mark205, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 206), ByShape.mark66, ByShape.mark206, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 66), (blockIndex 207), ByShape.mark66, ByShape.mark207, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 66), (blockIndex 208), ByShape.mark66, ByShape.mark208, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 66), (blockIndex 209), ByShape.mark66, ByShape.mark209, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 66), (blockIndex 210), ByShape.mark66, ByShape.mark210, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 66), (blockIndex 211), ByShape.mark66, ByShape.mark211, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 66), (blockIndex 212), ByShape.mark66, ByShape.mark212, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 66), (blockIndex 213), ByShape.mark66, ByShape.mark213, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 66), (blockIndex 214), ByShape.mark66, ByShape.mark214, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 66), (blockIndex 215), ByShape.mark66, ByShape.mark215, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 66), (blockIndex 216), ByShape.mark66, ByShape.mark216, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 217), ByShape.mark66, ByShape.mark217, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 218), ByShape.mark66, ByShape.mark218, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 219), ByShape.mark66, ByShape.mark219, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 220), ByShape.mark66, ByShape.mark220, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 221), ByShape.mark66, ByShape.mark221, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 222), ByShape.mark66, ByShape.mark222, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 223), ByShape.mark66, ByShape.mark223, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 224), ByShape.mark66, ByShape.mark224, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 225), ByShape.mark66, ByShape.mark225, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4768
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4800


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 232), ByShape.mark66, ByShape.mark232, ByShape.template190, [
      (EN.Certificate.SharedKeys.v37053,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
      (EN.Certificate.SharedKeys.v41131,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 66), (blockIndex 233), ByShape.mark66, ByShape.mark233, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove609)]⟩,
     ⟨(blockIndex 66), (blockIndex 234), ByShape.mark66, ByShape.mark234, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 235), ByShape.mark66, ByShape.mark235, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 66), (blockIndex 236), ByShape.mark66, ByShape.mark236, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 237), ByShape.mark66, ByShape.mark237, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 66), (blockIndex 238), ByShape.mark66, ByShape.mark238, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 239), ByShape.mark66, ByShape.mark239, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 240), ByShape.mark66, ByShape.mark240, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 241), ByShape.mark66, ByShape.mark241, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38821,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 66), (blockIndex 242), ByShape.mark66, ByShape.mark242, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 66), (blockIndex 243), ByShape.mark66, ByShape.mark243, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 244), ByShape.mark66, ByShape.mark244, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 245), ByShape.mark66, ByShape.mark245, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 246), ByShape.mark66, ByShape.mark246, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 247), ByShape.mark66, ByShape.mark247, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 248), ByShape.mark66, ByShape.mark248, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 249), ByShape.mark66, ByShape.mark249, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 250), ByShape.mark66, ByShape.mark250, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 251), ByShape.mark66, ByShape.mark251, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41224,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 66), (blockIndex 252), ByShape.mark66, ByShape.mark252, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 253), ByShape.mark66, ByShape.mark253, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 254), ByShape.mark66, ByShape.mark254, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38992,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 255), ByShape.mark66, ByShape.mark255, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 256), ByShape.mark66, ByShape.mark256, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38991,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 257), ByShape.mark66, ByShape.mark257, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38978,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 258), ByShape.mark66, ByShape.mark258, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38968,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 259), ByShape.mark66, ByShape.mark259, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 260), ByShape.mark66, ByShape.mark260, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 261), ByShape.mark66, ByShape.mark261, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 66), (blockIndex 262), ByShape.mark66, ByShape.mark262, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 263), ByShape.mark66, ByShape.mark263, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4800
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4832


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 264), ByShape.mark66, ByShape.mark264, ByShape.template194, [
      (EN.Certificate.SharedKeys.v37303,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
      (EN.Certificate.SharedKeys.v41252,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 265), ByShape.mark66, ByShape.mark265, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 266), ByShape.mark66, ByShape.mark266, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 267), ByShape.mark66, ByShape.mark267, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 268), ByShape.mark66, ByShape.mark268, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 269), ByShape.mark66, ByShape.mark269, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 270), ByShape.mark66, ByShape.mark270, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41217,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 66), (blockIndex 271), ByShape.mark66, ByShape.mark271, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 272), ByShape.mark66, ByShape.mark272, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 273), ByShape.mark66, ByShape.mark273, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39014,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 274), ByShape.mark66, ByShape.mark274, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39013,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 275), ByShape.mark66, ByShape.mark275, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39012,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 276), ByShape.mark66, ByShape.mark276, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 277), ByShape.mark66, ByShape.mark277, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38981,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 278), ByShape.mark66, ByShape.mark278, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38971,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 279), ByShape.mark66, ByShape.mark279, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 280), ByShape.mark66, ByShape.mark280, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39015,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 66), (blockIndex 281), ByShape.mark66, ByShape.mark281, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 282), ByShape.mark66, ByShape.mark282, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 66), (blockIndex 283), ByShape.mark66, ByShape.mark283, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 284), ByShape.mark66, ByShape.mark284, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 66), (blockIndex 285), ByShape.mark66, ByShape.mark285, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 286), ByShape.mark66, ByShape.mark286, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 287), ByShape.mark66, ByShape.mark287, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 288), ByShape.mark66, ByShape.mark288, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 66), (blockIndex 289), ByShape.mark66, ByShape.mark289, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 66), (blockIndex 290), ByShape.mark66, ByShape.mark290, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 66), (blockIndex 291), ByShape.mark66, ByShape.mark291, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 292), ByShape.mark66, ByShape.mark292, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 66), (blockIndex 293), ByShape.mark66, ByShape.mark293, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 294), ByShape.mark66, ByShape.mark294, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 66), (blockIndex 295), ByShape.mark66, ByShape.mark295, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4832
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4864


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 296), ByShape.mark66, ByShape.mark296, ByShape.template197, [
      (EN.Certificate.SharedKeys.v39838,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
      (EN.Certificate.SharedKeys.v41456,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 297), ByShape.mark66, ByShape.mark297, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 298), ByShape.mark66, ByShape.mark298, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 299), ByShape.mark66, ByShape.mark299, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 66), (blockIndex 300), ByShape.mark66, ByShape.mark300, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 66), (blockIndex 301), ByShape.mark66, ByShape.mark301, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), ByShape.mark69, ByShape.mark69, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), ByShape.mark69, ByShape.mark70, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), ByShape.mark69, ByShape.mark71, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), ByShape.mark69, ByShape.mark72, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), ByShape.mark69, ByShape.mark73, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), ByShape.mark69, ByShape.mark74, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), ByShape.mark69, ByShape.mark75, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), ByShape.mark69, ByShape.mark76, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), ByShape.mark69, ByShape.mark77, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), ByShape.mark69, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), ByShape.mark69, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), ByShape.mark69, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), ByShape.mark69, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), ByShape.mark69, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), ByShape.mark69, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29863,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 69), (blockIndex 113), ByShape.mark69, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 69), (blockIndex 114), ByShape.mark69, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29864,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 69), (blockIndex 115), ByShape.mark69, ByShape.mark115, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 69), (blockIndex 116), ByShape.mark69, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 117), ByShape.mark69, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 118), ByShape.mark69, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38535,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 119), ByShape.mark69, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 120), ByShape.mark69, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), ByShape.mark69, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 122), ByShape.mark69, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), ByShape.mark69, ByShape.mark123, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4864
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4896


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 124), ByShape.mark69, ByShape.mark124, ByShape.template201, [
      (EN.Certificate.SharedKeys.v32466,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v38661,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), ByShape.mark69, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), ByShape.mark69, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), ByShape.mark69, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), ByShape.mark69, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), ByShape.mark69, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), ByShape.mark69, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), ByShape.mark69, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), ByShape.mark69, ByShape.mark132, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), ByShape.mark69, ByShape.mark133, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), ByShape.mark69, ByShape.mark134, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), ByShape.mark69, ByShape.mark135, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), ByShape.mark69, ByShape.mark136, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), ByShape.mark69, ByShape.mark137, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), ByShape.mark69, ByShape.mark138, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), ByShape.mark69, ByShape.mark139, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), ByShape.mark69, ByShape.mark140, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), ByShape.mark69, ByShape.mark141, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39524,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), ByShape.mark69, ByShape.mark142, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), ByShape.mark69, ByShape.mark143, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), ByShape.mark69, ByShape.mark144, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), ByShape.mark69, ByShape.mark145, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), ByShape.mark69, ByShape.mark146, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), ByShape.mark69, ByShape.mark147, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), ByShape.mark69, ByShape.mark148, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), ByShape.mark69, ByShape.mark149, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), ByShape.mark69, ByShape.mark150, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), ByShape.mark69, ByShape.mark151, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 69), (blockIndex 173), ByShape.mark69, ByShape.mark173, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 174), ByShape.mark69, ByShape.mark174, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 175), ByShape.mark69, ByShape.mark175, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 176), ByShape.mark69, ByShape.mark176, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32277,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4896
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4928


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 177), ByShape.mark69, ByShape.mark177, ByShape.template204, [
      (EN.Certificate.SharedKeys.v32282,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
      (EN.Certificate.SharedKeys.v38552,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 178), ByShape.mark69, ByShape.mark178, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 179), ByShape.mark69, ByShape.mark179, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 180), ByShape.mark69, ByShape.mark180, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 69), (blockIndex 181), ByShape.mark69, ByShape.mark181, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 182), ByShape.mark69, ByShape.mark182, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 183), ByShape.mark69, ByShape.mark183, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 184), ByShape.mark69, ByShape.mark184, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 185), ByShape.mark69, ByShape.mark185, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38672,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 186), ByShape.mark69, ByShape.mark186, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 187), ByShape.mark69, ByShape.mark187, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38678,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 188), ByShape.mark69, ByShape.mark188, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 189), ByShape.mark69, ByShape.mark189, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 198), ByShape.mark69, ByShape.mark198, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 200), ByShape.mark69, ByShape.mark200, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 201), ByShape.mark69, ByShape.mark201, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 69), (blockIndex 202), ByShape.mark69, ByShape.mark202, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 203), ByShape.mark69, ByShape.mark203, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 204), ByShape.mark69, ByShape.mark204, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 205), ByShape.mark69, ByShape.mark205, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 206), ByShape.mark69, ByShape.mark206, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 69), (blockIndex 207), ByShape.mark69, ByShape.mark207, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 208), ByShape.mark69, ByShape.mark208, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 209), ByShape.mark69, ByShape.mark209, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 210), ByShape.mark69, ByShape.mark210, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 211), ByShape.mark69, ByShape.mark211, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 212), ByShape.mark69, ByShape.mark212, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 213), ByShape.mark69, ByShape.mark213, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 214), ByShape.mark69, ByShape.mark214, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 215), ByShape.mark69, ByShape.mark215, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 216), ByShape.mark69, ByShape.mark216, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 217), ByShape.mark69, ByShape.mark217, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4928
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4960


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 218), ByShape.mark69, ByShape.mark218, ByShape.template208, [
      (EN.Certificate.SharedKeys.v33757,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
      (EN.Certificate.SharedKeys.v39726,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 219), ByShape.mark69, ByShape.mark219, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 220), ByShape.mark69, ByShape.mark220, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 221), ByShape.mark69, ByShape.mark221, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 222), ByShape.mark69, ByShape.mark222, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39730,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 223), ByShape.mark69, ByShape.mark223, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 224), ByShape.mark69, ByShape.mark224, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 225), ByShape.mark69, ByShape.mark225, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39732,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 69), (blockIndex 234), ByShape.mark69, ByShape.mark234, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v41469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 235), ByShape.mark69, ByShape.mark235, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v41470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 236), ByShape.mark69, ByShape.mark236, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 237), ByShape.mark69, ByShape.mark237, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v41472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 69), (blockIndex 238), ByShape.mark69, ByShape.mark238, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v41462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 239), ByShape.mark69, ByShape.mark239, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v41477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 240), ByShape.mark69, ByShape.mark240, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v41479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 241), ByShape.mark69, ByShape.mark241, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v41474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 242), ByShape.mark69, ByShape.mark242, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v41475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 243), ByShape.mark69, ByShape.mark243, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40992,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 244), ByShape.mark69, ByShape.mark244, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 245), ByShape.mark69, ByShape.mark245, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 246), ByShape.mark69, ByShape.mark246, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41641,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 247), ByShape.mark69, ByShape.mark247, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 248), ByShape.mark69, ByShape.mark248, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 249), ByShape.mark69, ByShape.mark249, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 250), ByShape.mark69, ByShape.mark250, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41644,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 251), ByShape.mark69, ByShape.mark251, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41001,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 69), (blockIndex 252), ByShape.mark69, ByShape.mark252, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 253), ByShape.mark69, ByShape.mark253, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 254), ByShape.mark69, ByShape.mark254, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 255), ByShape.mark69, ByShape.mark255, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 256), ByShape.mark69, ByShape.mark256, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 257), ByShape.mark69, ByShape.mark257, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4960
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4992


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 258), ByShape.mark69, ByShape.mark258, ByShape.template211, [
      (EN.Certificate.SharedKeys.v41076,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v41747,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 259), ByShape.mark69, ByShape.mark259, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 260), ByShape.mark69, ByShape.mark260, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 261), ByShape.mark69, ByShape.mark261, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 69), (blockIndex 262), ByShape.mark69, ByShape.mark262, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 263), ByShape.mark69, ByShape.mark263, ByShape.template212, [
       (EN.Certificate.SharedKeys.v40993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 264), ByShape.mark69, ByShape.mark264, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 265), ByShape.mark69, ByShape.mark265, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41005,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 266), ByShape.mark69, ByShape.mark266, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41013,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 267), ByShape.mark69, ByShape.mark267, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41010,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 268), ByShape.mark69, ByShape.mark268, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41008,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 269), ByShape.mark69, ByShape.mark269, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41012,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41657,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 270), ByShape.mark69, ByShape.mark270, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41011,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 69), (blockIndex 271), ByShape.mark69, ByShape.mark271, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 272), ByShape.mark69, ByShape.mark272, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 273), ByShape.mark69, ByShape.mark273, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 274), ByShape.mark69, ByShape.mark274, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 275), ByShape.mark69, ByShape.mark275, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41730,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 276), ByShape.mark69, ByShape.mark276, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 277), ByShape.mark69, ByShape.mark277, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 278), ByShape.mark69, ByShape.mark278, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41086,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 279), ByShape.mark69, ByShape.mark279, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 280), ByShape.mark69, ByShape.mark280, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41087,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 69), (blockIndex 281), ByShape.mark69, ByShape.mark281, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 282), ByShape.mark69, ByShape.mark282, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 283), ByShape.mark69, ByShape.mark283, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 284), ByShape.mark69, ByShape.mark284, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 285), ByShape.mark69, ByShape.mark285, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 286), ByShape.mark69, ByShape.mark286, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 287), ByShape.mark69, ByShape.mark287, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 288), ByShape.mark69, ByShape.mark288, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 289), ByShape.mark69, ByShape.mark289, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4992
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5024


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 290), ByShape.mark69, ByShape.mark290, ByShape.template214, [
      (EN.Certificate.SharedKeys.v41363,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
      (EN.Certificate.SharedKeys.v41842,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 69), (blockIndex 291), ByShape.mark69, ByShape.mark291, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 292), ByShape.mark69, ByShape.mark292, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 293), ByShape.mark69, ByShape.mark293, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 294), ByShape.mark69, ByShape.mark294, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 295), ByShape.mark69, ByShape.mark295, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 296), ByShape.mark69, ByShape.mark296, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 297), ByShape.mark69, ByShape.mark297, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 298), ByShape.mark69, ByShape.mark298, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 299), ByShape.mark69, ByShape.mark299, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 300), ByShape.mark69, ByShape.mark300, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 69), (blockIndex 301), ByShape.mark69, ByShape.mark301, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), ByShape.mark71, ByShape.mark71, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), ByShape.mark71, ByShape.mark72, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), ByShape.mark71, ByShape.mark73, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), ByShape.mark71, ByShape.mark74, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), ByShape.mark71, ByShape.mark75, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 71), (blockIndex 76), ByShape.mark71, ByShape.mark76, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), ByShape.mark71, ByShape.mark77, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 71), (blockIndex 108), ByShape.mark71, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), ByShape.mark71, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), ByShape.mark71, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 71), (blockIndex 112), ByShape.mark71, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 113), ByShape.mark71, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 114), ByShape.mark71, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 115), ByShape.mark71, ByShape.mark115, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 71), (blockIndex 116), ByShape.mark71, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38535,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 117), ByShape.mark71, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32277,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 118), ByShape.mark71, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 119), ByShape.mark71, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 120), ByShape.mark71, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 121), ByShape.mark71, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5024
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5056


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 122), ByShape.mark71, ByShape.mark122, ByShape.template200, [
      (EN.Certificate.SharedKeys.v32292,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
      (EN.Certificate.SharedKeys.v38569,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 123), ByShape.mark71, ByShape.mark123, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 71), (blockIndex 124), ByShape.mark71, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 125), ByShape.mark71, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 126), ByShape.mark71, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 127), ByShape.mark71, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 128), ByShape.mark71, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 71), (blockIndex 129), ByShape.mark71, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 130), ByShape.mark71, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 131), ByShape.mark71, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 71), (blockIndex 132), ByShape.mark71, ByShape.mark132, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), ByShape.mark71, ByShape.mark133, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 134), ByShape.mark71, ByShape.mark134, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 135), ByShape.mark71, ByShape.mark135, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), ByShape.mark71, ByShape.mark136, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), ByShape.mark71, ByShape.mark137, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), ByShape.mark71, ByShape.mark138, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), ByShape.mark71, ByShape.mark139, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), ByShape.mark71, ByShape.mark140, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), ByShape.mark71, ByShape.mark141, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), ByShape.mark71, ByShape.mark142, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), ByShape.mark71, ByShape.mark143, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), ByShape.mark71, ByShape.mark144, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), ByShape.mark71, ByShape.mark145, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), ByShape.mark71, ByShape.mark146, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), ByShape.mark71, ByShape.mark147, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), ByShape.mark71, ByShape.mark148, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 149), ByShape.mark71, ByShape.mark149, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), ByShape.mark71, ByShape.mark150, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), ByShape.mark71, ByShape.mark151, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 71), (blockIndex 173), ByShape.mark71, ByShape.mark173, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 174), ByShape.mark71, ByShape.mark174, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5056
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5088


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 175), ByShape.mark71, ByShape.mark175, ByShape.template204, [
      (EN.Certificate.SharedKeys.v32303,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
      (EN.Certificate.SharedKeys.v38574,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 176), ByShape.mark71, ByShape.mark176, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 177), ByShape.mark71, ByShape.mark177, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 178), ByShape.mark71, ByShape.mark178, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 179), ByShape.mark71, ByShape.mark179, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 180), ByShape.mark71, ByShape.mark180, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 71), (blockIndex 181), ByShape.mark71, ByShape.mark181, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), ByShape.mark71, ByShape.mark182, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), ByShape.mark71, ByShape.mark183, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), ByShape.mark71, ByShape.mark184, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), ByShape.mark71, ByShape.mark185, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 71), (blockIndex 186), ByShape.mark71, ByShape.mark186, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 187), ByShape.mark71, ByShape.mark187, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), ByShape.mark71, ByShape.mark188, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 71), (blockIndex 189), ByShape.mark71, ByShape.mark189, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), ByShape.mark71, ByShape.mark200, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), ByShape.mark71, ByShape.mark202, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), ByShape.mark71, ByShape.mark203, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), ByShape.mark71, ByShape.mark204, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 71), (blockIndex 205), ByShape.mark71, ByShape.mark205, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), ByShape.mark71, ByShape.mark206, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v37475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 71), (blockIndex 207), ByShape.mark71, ByShape.mark207, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), ByShape.mark71, ByShape.mark208, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), ByShape.mark71, ByShape.mark209, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), ByShape.mark71, ByShape.mark210, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), ByShape.mark71, ByShape.mark211, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 212), ByShape.mark71, ByShape.mark212, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 213), ByShape.mark71, ByShape.mark213, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), ByShape.mark71, ByShape.mark214, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), ByShape.mark71, ByShape.mark215, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), ByShape.mark71, ByShape.mark216, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), ByShape.mark71, ByShape.mark217, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5088
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5120


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 218), ByShape.mark71, ByShape.mark218, ByShape.template208, [
      (EN.Certificate.SharedKeys.v33795,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
      (EN.Certificate.SharedKeys.v39756,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 219), ByShape.mark71, ByShape.mark219, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), ByShape.mark71, ByShape.mark220, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33768,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), ByShape.mark71, ByShape.mark221, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), ByShape.mark71, ByShape.mark222, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), ByShape.mark71, ByShape.mark223, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), ByShape.mark71, ByShape.mark224, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), ByShape.mark71, ByShape.mark225, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 71), (blockIndex 234), ByShape.mark71, ByShape.mark234, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 235), ByShape.mark71, ByShape.mark235, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 238), ByShape.mark71, ByShape.mark238, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v41464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 71), (blockIndex 239), ByShape.mark71, ByShape.mark239, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 240), ByShape.mark71, ByShape.mark240, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 241), ByShape.mark71, ByShape.mark241, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v41476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 242), ByShape.mark71, ByShape.mark242, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 71), (blockIndex 243), ByShape.mark71, ByShape.mark243, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 244), ByShape.mark71, ByShape.mark244, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41005,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 245), ByShape.mark71, ByShape.mark245, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41015,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 246), ByShape.mark71, ByShape.mark246, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41017,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 247), ByShape.mark71, ByShape.mark247, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 248), ByShape.mark71, ByShape.mark248, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 249), ByShape.mark71, ByShape.mark249, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 250), ByShape.mark71, ByShape.mark250, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41021,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 251), ByShape.mark71, ByShape.mark251, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41678,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 71), (blockIndex 252), ByShape.mark71, ByShape.mark252, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 253), ByShape.mark71, ByShape.mark253, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 254), ByShape.mark71, ByShape.mark254, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 255), ByShape.mark71, ByShape.mark255, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 256), ByShape.mark71, ByShape.mark256, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41732,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 257), ByShape.mark71, ByShape.mark257, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41095,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 258), ByShape.mark71, ByShape.mark258, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 259), ByShape.mark71, ByShape.mark259, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5120
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5152


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 260), ByShape.mark71, ByShape.mark260, ByShape.template211, [
      (EN.Certificate.SharedKeys.v41096,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v41782,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 261), ByShape.mark71, ByShape.mark261, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 71), (blockIndex 262), ByShape.mark71, ByShape.mark262, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 263), ByShape.mark71, ByShape.mark263, ByShape.template212, [
       (EN.Certificate.SharedKeys.v40996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41641,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 264), ByShape.mark71, ByShape.mark264, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 265), ByShape.mark71, ByShape.mark265, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41017,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 266), ByShape.mark71, ByShape.mark266, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 267), ByShape.mark71, ByShape.mark267, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41037,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 268), ByShape.mark71, ByShape.mark268, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 269), ByShape.mark71, ByShape.mark269, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 270), ByShape.mark71, ByShape.mark270, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 71), (blockIndex 271), ByShape.mark71, ByShape.mark271, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 272), ByShape.mark71, ByShape.mark272, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 273), ByShape.mark71, ByShape.mark273, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41788,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 274), ByShape.mark71, ByShape.mark274, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 275), ByShape.mark71, ByShape.mark275, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41733,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 276), ByShape.mark71, ByShape.mark276, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 277), ByShape.mark71, ByShape.mark277, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41794,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 278), ByShape.mark71, ByShape.mark278, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41101,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41789,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 279), ByShape.mark71, ByShape.mark279, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41792,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 280), ByShape.mark71, ByShape.mark280, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41791,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 71), (blockIndex 281), ByShape.mark71, ByShape.mark281, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 282), ByShape.mark71, ByShape.mark282, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 71), (blockIndex 283), ByShape.mark71, ByShape.mark283, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 284), ByShape.mark71, ByShape.mark284, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 285), ByShape.mark71, ByShape.mark285, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 286), ByShape.mark71, ByShape.mark286, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 71), (blockIndex 287), ByShape.mark71, ByShape.mark287, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 288), ByShape.mark71, ByShape.mark288, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 71), (blockIndex 289), ByShape.mark71, ByShape.mark289, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 290), ByShape.mark71, ByShape.mark290, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 71), (blockIndex 291), ByShape.mark71, ByShape.mark291, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5152
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5184


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 292), ByShape.mark71, ByShape.mark292, ByShape.template215, [
      (EN.Certificate.SharedKeys.v41416,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
      (EN.Certificate.SharedKeys.v41877,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 71), (blockIndex 293), ByShape.mark71, ByShape.mark293, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 294), ByShape.mark71, ByShape.mark294, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 295), ByShape.mark71, ByShape.mark295, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 296), ByShape.mark71, ByShape.mark296, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 297), ByShape.mark71, ByShape.mark297, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 71), (blockIndex 298), ByShape.mark71, ByShape.mark298, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 299), ByShape.mark71, ByShape.mark299, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 71), (blockIndex 300), ByShape.mark71, ByShape.mark300, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 71), (blockIndex 301), ByShape.mark71, ByShape.mark301, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), ByShape.mark73, ByShape.mark73, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), ByShape.mark73, ByShape.mark74, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21243,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), ByShape.mark73, ByShape.mark75, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), ByShape.mark73, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 73), (blockIndex 112), ByShape.mark73, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 73), (blockIndex 113), ByShape.mark73, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 73), (blockIndex 114), ByShape.mark73, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), ByShape.mark73, ByShape.mark115, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 73), (blockIndex 116), ByShape.mark73, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32268,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 117), ByShape.mark73, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32278,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 118), ByShape.mark73, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 119), ByShape.mark73, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 120), ByShape.mark73, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 121), ByShape.mark73, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), ByShape.mark73, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), ByShape.mark73, ByShape.mark123, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 73), (blockIndex 124), ByShape.mark73, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 125), ByShape.mark73, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), ByShape.mark73, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 127), ByShape.mark73, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), ByShape.mark73, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 73), (blockIndex 129), ByShape.mark73, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5184
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5216


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 130), ByShape.mark73, ByShape.mark130, ByShape.template201, [
      (EN.Certificate.SharedKeys.v32499,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v38690,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), ByShape.mark73, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 73), (blockIndex 132), ByShape.mark73, ByShape.mark132, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), ByShape.mark73, ByShape.mark133, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 134), ByShape.mark73, ByShape.mark134, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), ByShape.mark73, ByShape.mark135, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39540,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), ByShape.mark73, ByShape.mark136, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), ByShape.mark73, ByShape.mark137, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), ByShape.mark73, ByShape.mark138, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 139), ByShape.mark73, ByShape.mark139, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), ByShape.mark73, ByShape.mark140, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), ByShape.mark73, ByShape.mark141, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), ByShape.mark73, ByShape.mark142, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), ByShape.mark73, ByShape.mark143, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), ByShape.mark73, ByShape.mark144, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39736,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), ByShape.mark73, ByShape.mark145, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39737,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), ByShape.mark73, ByShape.mark146, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), ByShape.mark73, ByShape.mark147, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), ByShape.mark73, ByShape.mark148, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33788,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), ByShape.mark73, ByShape.mark149, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33792,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), ByShape.mark73, ByShape.mark150, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33791,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), ByShape.mark73, ByShape.mark151, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33794,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 73), (blockIndex 238), ByShape.mark73, ByShape.mark238, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 73), (blockIndex 239), ByShape.mark73, ByShape.mark239, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v41468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 73), (blockIndex 241), ByShape.mark73, ByShape.mark241, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 73), (blockIndex 243), ByShape.mark73, ByShape.mark243, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 244), ByShape.mark73, ByShape.mark244, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41006,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 245), ByShape.mark73, ByShape.mark245, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), ByShape.mark73, ByShape.mark246, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 247), ByShape.mark73, ByShape.mark247, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41029,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 248), ByShape.mark73, ByShape.mark248, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41027,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), ByShape.mark73, ByShape.mark249, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41672,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5216
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5248


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 250), ByShape.mark73, ByShape.mark250, ByShape.template210, [
      (EN.Certificate.SharedKeys.v41030,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v41667,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), ByShape.mark73, ByShape.mark251, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41031,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 73), (blockIndex 252), ByShape.mark73, ByShape.mark252, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 253), ByShape.mark73, ByShape.mark253, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), ByShape.mark73, ByShape.mark254, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41768,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), ByShape.mark73, ByShape.mark255, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 256), ByShape.mark73, ByShape.mark256, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41731,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), ByShape.mark73, ByShape.mark257, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), ByShape.mark73, ByShape.mark258, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41770,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 259), ByShape.mark73, ByShape.mark259, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), ByShape.mark73, ByShape.mark260, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 261), ByShape.mark73, ByShape.mark261, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41095,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 73), (blockIndex 281), ByShape.mark73, ByShape.mark281, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 73), (blockIndex 283), ByShape.mark73, ByShape.mark283, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 73), (blockIndex 285), ByShape.mark73, ByShape.mark285, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 73), (blockIndex 286), ByShape.mark73, ByShape.mark286, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 73), (blockIndex 289), ByShape.mark73, ByShape.mark289, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 73), (blockIndex 291), ByShape.mark73, ByShape.mark291, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 73), (blockIndex 293), ByShape.mark73, ByShape.mark293, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 73), (blockIndex 295), ByShape.mark73, ByShape.mark295, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 73), (blockIndex 296), ByShape.mark73, ByShape.mark296, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 73), (blockIndex 297), ByShape.mark73, ByShape.mark297, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 73), (blockIndex 300), ByShape.mark73, ByShape.mark300, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), ByShape.mark74, ByShape.mark74, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21256,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), ByShape.mark74, ByShape.mark75, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v31618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), ByShape.mark74, ByShape.mark76, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), ByShape.mark74, ByShape.mark77, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v31621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 74), (blockIndex 112), ByShape.mark74, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), ByShape.mark74, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), ByShape.mark74, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), ByShape.mark74, ByShape.mark115, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 74), (blockIndex 116), ByShape.mark74, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5248
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5280


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 117), ByShape.mark74, ByShape.mark117, ByShape.template200, [
      (EN.Certificate.SharedKeys.v32281,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
      (EN.Certificate.SharedKeys.v38549,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), ByShape.mark74, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), ByShape.mark74, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), ByShape.mark74, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 121), ByShape.mark74, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), ByShape.mark74, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), ByShape.mark74, ByShape.mark123, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), ByShape.mark74, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), ByShape.mark74, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), ByShape.mark74, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), ByShape.mark74, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), ByShape.mark74, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), ByShape.mark74, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), ByShape.mark74, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), ByShape.mark74, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), ByShape.mark74, ByShape.mark132, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), ByShape.mark74, ByShape.mark133, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), ByShape.mark74, ByShape.mark134, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), ByShape.mark74, ByShape.mark135, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), ByShape.mark74, ByShape.mark136, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), ByShape.mark74, ByShape.mark137, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), ByShape.mark74, ByShape.mark138, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), ByShape.mark74, ByShape.mark139, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), ByShape.mark74, ByShape.mark140, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), ByShape.mark74, ByShape.mark141, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), ByShape.mark74, ByShape.mark142, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), ByShape.mark74, ByShape.mark143, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), ByShape.mark74, ByShape.mark144, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), ByShape.mark74, ByShape.mark145, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), ByShape.mark74, ByShape.mark146, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), ByShape.mark74, ByShape.mark147, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), ByShape.mark74, ByShape.mark148, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5280
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5312


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 149), ByShape.mark74, ByShape.mark149, ByShape.template203, [
      (EN.Certificate.SharedKeys.v33818,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
      (EN.Certificate.SharedKeys.v39785,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), ByShape.mark74, ByShape.mark150, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), ByShape.mark74, ByShape.mark151, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), ByShape.mark74, ByShape.mark173, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), ByShape.mark74, ByShape.mark174, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), ByShape.mark74, ByShape.mark175, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), ByShape.mark74, ByShape.mark176, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), ByShape.mark74, ByShape.mark177, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), ByShape.mark74, ByShape.mark178, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), ByShape.mark74, ByShape.mark179, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), ByShape.mark74, ByShape.mark180, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), ByShape.mark74, ByShape.mark181, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), ByShape.mark74, ByShape.mark182, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), ByShape.mark74, ByShape.mark183, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), ByShape.mark74, ByShape.mark184, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), ByShape.mark74, ByShape.mark185, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), ByShape.mark74, ByShape.mark186, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), ByShape.mark74, ByShape.mark187, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), ByShape.mark74, ByShape.mark188, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), ByShape.mark74, ByShape.mark189, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), ByShape.mark74, ByShape.mark203, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), ByShape.mark74, ByShape.mark205, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), ByShape.mark74, ByShape.mark206, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v37493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove574)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), ByShape.mark74, ByShape.mark207, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), ByShape.mark74, ByShape.mark208, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), ByShape.mark74, ByShape.mark209, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), ByShape.mark74, ByShape.mark210, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), ByShape.mark74, ByShape.mark211, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), ByShape.mark74, ByShape.mark212, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), ByShape.mark74, ByShape.mark213, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), ByShape.mark74, ByShape.mark214, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), ByShape.mark74, ByShape.mark215, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5312
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5344


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 216), ByShape.mark74, ByShape.mark216, ByShape.template208, [
      (EN.Certificate.SharedKeys.v33762,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
      (EN.Certificate.SharedKeys.v39734,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), ByShape.mark74, ByShape.mark217, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), ByShape.mark74, ByShape.mark218, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), ByShape.mark74, ByShape.mark219, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), ByShape.mark74, ByShape.mark220, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), ByShape.mark74, ByShape.mark221, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), ByShape.mark74, ByShape.mark222, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), ByShape.mark74, ByShape.mark223, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), ByShape.mark74, ByShape.mark224, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), ByShape.mark74, ByShape.mark225, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 239), ByShape.mark74, ByShape.mark239, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v41489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 74), (blockIndex 240), ByShape.mark74, ByShape.mark240, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v41490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 74), (blockIndex 241), ByShape.mark74, ByShape.mark241, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v41486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 74), (blockIndex 242), ByShape.mark74, ByShape.mark242, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v41488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove614)]⟩,
     ⟨(blockIndex 74), (blockIndex 243), ByShape.mark74, ByShape.mark243, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 244), ByShape.mark74, ByShape.mark244, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41010,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 245), ByShape.mark74, ByShape.mark245, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 246), ByShape.mark74, ByShape.mark246, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41037,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 247), ByShape.mark74, ByShape.mark247, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), ByShape.mark74, ByShape.mark248, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), ByShape.mark74, ByShape.mark249, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), ByShape.mark74, ByShape.mark250, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41056,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), ByShape.mark74, ByShape.mark251, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 74), (blockIndex 252), ByShape.mark74, ByShape.mark252, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 253), ByShape.mark74, ByShape.mark253, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), ByShape.mark74, ByShape.mark254, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41095,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), ByShape.mark74, ByShape.mark255, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41794,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 256), ByShape.mark74, ByShape.mark256, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41739,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), ByShape.mark74, ByShape.mark257, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), ByShape.mark74, ByShape.mark258, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), ByShape.mark74, ByShape.mark259, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41117,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), ByShape.mark74, ByShape.mark260, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5344
end
end
end

/- ENReplay.Batches.ProofsBlock342.B0021 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5376


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 261), ByShape.mark74, ByShape.mark261, ByShape.template211, [
      (EN.Certificate.SharedKeys.v41116,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v41820,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), ByShape.mark74, ByShape.mark262, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41013,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), ByShape.mark74, ByShape.mark263, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), ByShape.mark74, ByShape.mark264, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 265), ByShape.mark74, ByShape.mark265, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), ByShape.mark74, ByShape.mark266, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 267), ByShape.mark74, ByShape.mark267, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), ByShape.mark74, ByShape.mark268, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), ByShape.mark74, ByShape.mark269, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), ByShape.mark74, ByShape.mark270, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 74), (blockIndex 271), ByShape.mark74, ByShape.mark271, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), ByShape.mark74, ByShape.mark272, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 273), ByShape.mark74, ByShape.mark273, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), ByShape.mark74, ByShape.mark274, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), ByShape.mark74, ByShape.mark275, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), ByShape.mark74, ByShape.mark276, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 277), ByShape.mark74, ByShape.mark277, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41117,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 278), ByShape.mark74, ByShape.mark278, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41108,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), ByShape.mark74, ByShape.mark279, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), ByShape.mark74, ByShape.mark280, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), ByShape.mark74, ByShape.mark281, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), ByShape.mark74, ByShape.mark282, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), ByShape.mark74, ByShape.mark283, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), ByShape.mark74, ByShape.mark284, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), ByShape.mark74, ByShape.mark285, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), ByShape.mark74, ByShape.mark286, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), ByShape.mark74, ByShape.mark287, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), ByShape.mark74, ByShape.mark288, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 74), (blockIndex 289), ByShape.mark74, ByShape.mark289, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), ByShape.mark74, ByShape.mark290, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), ByShape.mark74, ByShape.mark291, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), ByShape.mark74, ByShape.mark292, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove664)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5376
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5408


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 293), ByShape.mark74, ByShape.mark293, ByShape.template215, [
      (EN.Certificate.SharedKeys.v41438,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
      (EN.Certificate.SharedKeys.v41898,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), ByShape.mark74, ByShape.mark294, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 74), (blockIndex 295), ByShape.mark74, ByShape.mark295, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 296), ByShape.mark74, ByShape.mark296, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 297), ByShape.mark74, ByShape.mark297, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 74), (blockIndex 298), ByShape.mark74, ByShape.mark298, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 74), (blockIndex 299), ByShape.mark74, ByShape.mark299, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 74), (blockIndex 300), ByShape.mark74, ByShape.mark300, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 74), (blockIndex 301), ByShape.mark74, ByShape.mark301, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), ByShape.mark75, ByShape.mark75, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), ByShape.mark75, ByShape.mark77, ByShape.template198, [
       (EN.Certificate.SharedKeys.v21254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 75), (blockIndex 113), ByShape.mark75, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v37478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), ByShape.mark75, ByShape.mark115, ByShape.template199, [
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v37482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 75), (blockIndex 116), ByShape.mark75, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), ByShape.mark75, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 118), ByShape.mark75, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), ByShape.mark75, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), ByShape.mark75, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), ByShape.mark75, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), ByShape.mark75, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), ByShape.mark75, ByShape.mark123, ByShape.template200, [
       (EN.Certificate.SharedKeys.v32315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v38588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), ByShape.mark75, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), ByShape.mark75, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), ByShape.mark75, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), ByShape.mark75, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), ByShape.mark75, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), ByShape.mark75, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 130), ByShape.mark75, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), ByShape.mark75, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), ByShape.mark75, ByShape.mark132, ByShape.template201, [
       (EN.Certificate.SharedKeys.v32512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), ByShape.mark75, ByShape.mark133, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), ByShape.mark75, ByShape.mark134, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5408
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5440


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 135), ByShape.mark75, ByShape.mark135, ByShape.template202, [
      (EN.Certificate.SharedKeys.v33467,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v39553,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), ByShape.mark75, ByShape.mark136, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), ByShape.mark75, ByShape.mark137, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), ByShape.mark75, ByShape.mark138, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), ByShape.mark75, ByShape.mark139, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), ByShape.mark75, ByShape.mark140, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), ByShape.mark75, ByShape.mark141, ByShape.template202, [
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), ByShape.mark75, ByShape.mark142, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), ByShape.mark75, ByShape.mark143, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39728,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), ByShape.mark75, ByShape.mark144, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), ByShape.mark75, ByShape.mark145, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), ByShape.mark75, ByShape.mark146, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33770,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), ByShape.mark75, ByShape.mark147, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), ByShape.mark75, ByShape.mark148, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), ByShape.mark75, ByShape.mark149, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), ByShape.mark75, ByShape.mark150, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), ByShape.mark75, ByShape.mark151, ByShape.template203, [
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v39777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), ByShape.mark75, ByShape.mark173, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), ByShape.mark75, ByShape.mark174, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38540,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), ByShape.mark75, ByShape.mark175, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), ByShape.mark75, ByShape.mark176, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), ByShape.mark75, ByShape.mark177, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), ByShape.mark75, ByShape.mark178, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), ByShape.mark75, ByShape.mark179, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), ByShape.mark75, ByShape.mark180, ByShape.template204, [
       (EN.Certificate.SharedKeys.v32329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v38603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), ByShape.mark75, ByShape.mark181, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), ByShape.mark75, ByShape.mark182, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), ByShape.mark75, ByShape.mark183, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), ByShape.mark75, ByShape.mark184, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), ByShape.mark75, ByShape.mark185, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), ByShape.mark75, ByShape.mark186, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), ByShape.mark75, ByShape.mark187, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v38714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5440
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5472


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 188), ByShape.mark75, ByShape.mark188, ByShape.template205, [
      (EN.Certificate.SharedKeys.v32515,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
      (EN.Certificate.SharedKeys.v38711,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), ByShape.mark75, ByShape.mark189, ByShape.template205, [
       (EN.Certificate.SharedKeys.v32522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v38719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), ByShape.mark75, ByShape.mark206, ByShape.template206, [
       (EN.Certificate.SharedKeys.v29903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v37492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove575)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), ByShape.mark75, ByShape.mark207, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), ByShape.mark75, ByShape.mark208, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), ByShape.mark75, ByShape.mark209, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), ByShape.mark75, ByShape.mark210, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), ByShape.mark75, ByShape.mark211, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), ByShape.mark75, ByShape.mark212, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), ByShape.mark75, ByShape.mark213, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), ByShape.mark75, ByShape.mark214, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), ByShape.mark75, ByShape.mark215, ByShape.template207, [
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v39600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove578)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), ByShape.mark75, ByShape.mark216, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39733,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), ByShape.mark75, ByShape.mark217, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), ByShape.mark75, ByShape.mark218, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), ByShape.mark75, ByShape.mark219, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), ByShape.mark75, ByShape.mark220, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), ByShape.mark75, ByShape.mark221, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), ByShape.mark75, ByShape.mark222, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39789,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), ByShape.mark75, ByShape.mark223, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), ByShape.mark75, ByShape.mark224, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), ByShape.mark75, ByShape.mark225, ByShape.template208, [
       (EN.Certificate.SharedKeys.v33829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v39796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove580)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), ByShape.mark75, ByShape.mark241, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v41485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), ByShape.mark75, ByShape.mark242, ByShape.template209, [
       (EN.Certificate.SharedKeys.v40910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), ByShape.mark75, ByShape.mark243, ByShape.template210, [
       (EN.Certificate.SharedKeys.v40998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), ByShape.mark75, ByShape.mark244, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41009,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), ByShape.mark75, ByShape.mark245, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), ByShape.mark75, ByShape.mark246, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), ByShape.mark75, ByShape.mark247, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), ByShape.mark75, ByShape.mark248, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), ByShape.mark75, ByShape.mark249, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), ByShape.mark75, ByShape.mark250, ByShape.template210, [
       (EN.Certificate.SharedKeys.v41051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v41709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5472
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5504


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 251), ByShape.mark75, ByShape.mark251, ByShape.template210, [
      (EN.Certificate.SharedKeys.v41052,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v41714,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), ByShape.mark75, ByShape.mark252, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), ByShape.mark75, ByShape.mark253, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41087,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), ByShape.mark75, ByShape.mark254, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), ByShape.mark75, ByShape.mark255, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41793,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), ByShape.mark75, ByShape.mark256, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v41738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), ByShape.mark75, ByShape.mark257, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), ByShape.mark75, ByShape.mark258, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), ByShape.mark75, ByShape.mark259, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41113,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), ByShape.mark75, ByShape.mark260, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), ByShape.mark75, ByShape.mark261, ByShape.template211, [
       (EN.Certificate.SharedKeys.v41112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v41819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 75), (blockIndex 262), ByShape.mark75, ByShape.mark262, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41014,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), ByShape.mark75, ByShape.mark263, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41648,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), ByShape.mark75, ByShape.mark264, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), ByShape.mark75, ByShape.mark265, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), ByShape.mark75, ByShape.mark266, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 267), ByShape.mark75, ByShape.mark267, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), ByShape.mark75, ByShape.mark268, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), ByShape.mark75, ByShape.mark269, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41066,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), ByShape.mark75, ByShape.mark270, ByShape.template212, [
       (EN.Certificate.SharedKeys.v41063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v41711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), ByShape.mark75, ByShape.mark271, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), ByShape.mark75, ByShape.mark272, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), ByShape.mark75, ByShape.mark273, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41795,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), ByShape.mark75, ByShape.mark274, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41786,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), ByShape.mark75, ByShape.mark275, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), ByShape.mark75, ByShape.mark276, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), ByShape.mark75, ByShape.mark277, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v41828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 278), ByShape.mark75, ByShape.mark278, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41108,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), ByShape.mark75, ByShape.mark279, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41117,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41821,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 280), ByShape.mark75, ByShape.mark280, ByShape.template213, [
       (EN.Certificate.SharedKeys.v41113,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v41816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), ByShape.mark75, ByShape.mark281, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), ByShape.mark75, ByShape.mark282, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove658)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5504
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5536


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 283), ByShape.mark75, ByShape.mark283, ByShape.template214, [
      (EN.Certificate.SharedKeys.v41380,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
      (EN.Certificate.SharedKeys.v41857,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), ByShape.mark75, ByShape.mark284, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), ByShape.mark75, ByShape.mark285, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), ByShape.mark75, ByShape.mark286, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), ByShape.mark75, ByShape.mark287, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41864,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), ByShape.mark75, ByShape.mark288, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), ByShape.mark75, ByShape.mark289, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v41857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 75), (blockIndex 290), ByShape.mark75, ByShape.mark290, ByShape.template214, [
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v41859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), ByShape.mark75, ByShape.mark291, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), ByShape.mark75, ByShape.mark292, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), ByShape.mark75, ByShape.mark293, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 75), (blockIndex 294), ByShape.mark75, ByShape.mark294, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), ByShape.mark75, ByShape.mark295, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), ByShape.mark75, ByShape.mark296, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), ByShape.mark75, ByShape.mark297, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), ByShape.mark75, ByShape.mark298, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 75), (blockIndex 299), ByShape.mark75, ByShape.mark299, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), ByShape.mark75, ByShape.mark300, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v41897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), ByShape.mark75, ByShape.mark301, ByShape.template215, [
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v41899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 116), (blockIndex 116), ByShape.mark116, ByShape.mark116, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23644,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 116), (blockIndex 117), ByShape.mark116, ByShape.mark117, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23636,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 116), (blockIndex 119), ByShape.mark116, ByShape.mark119, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 116), (blockIndex 120), ByShape.mark116, ByShape.mark120, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 116), (blockIndex 121), ByShape.mark116, ByShape.mark121, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 116), (blockIndex 122), ByShape.mark116, ByShape.mark122, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v43754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 116), (blockIndex 124), ByShape.mark116, ByShape.mark124, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 116), (blockIndex 125), ByShape.mark116, ByShape.mark125, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 116), (blockIndex 127), ByShape.mark116, ByShape.mark127, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 116), (blockIndex 128), ByShape.mark116, ByShape.mark128, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 116), (blockIndex 129), ByShape.mark116, ByShape.mark129, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 116), (blockIndex 130), ByShape.mark116, ByShape.mark130, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 116), (blockIndex 131), ByShape.mark116, ByShape.mark131, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove487)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5536
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5568


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 133), ByShape.mark116, ByShape.mark133, ByShape.template218,
      [(EN.Certificate.SharedKeys.v33151,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v43921,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 134), ByShape.mark116, ByShape.mark134, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 136), ByShape.mark116, ByShape.mark136, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 137), ByShape.mark116, ByShape.mark137, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 138), ByShape.mark116, ByShape.mark138, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33153,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 139), ByShape.mark116, ByShape.mark139, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 140), ByShape.mark116, ByShape.mark140, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 116), (blockIndex 142), ByShape.mark116, ByShape.mark142, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43972,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 143), ByShape.mark116, ByShape.mark143, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43974,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 145), ByShape.mark116, ByShape.mark145, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43975,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 146), ByShape.mark116, ByShape.mark146, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 147), ByShape.mark116, ByShape.mark147, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43977,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 148), ByShape.mark116, ByShape.mark148, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43976,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 149), ByShape.mark116, ByShape.mark149, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43980,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 150), ByShape.mark116, ByShape.mark150, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43978,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 116), (blockIndex 173), ByShape.mark116, ByShape.mark173, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 174), ByShape.mark116, ByShape.mark174, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove582)]⟩,
     ⟨(blockIndex 116), (blockIndex 176), ByShape.mark116, ByShape.mark176, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 177), ByShape.mark116, ByShape.mark177, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 178), ByShape.mark116, ByShape.mark178, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 179), ByShape.mark116, ByShape.mark179, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v44812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 180), ByShape.mark116, ByShape.mark180, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove581)]⟩,
     ⟨(blockIndex 116), (blockIndex 181), ByShape.mark116, ByShape.mark181, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 182), ByShape.mark116, ByShape.mark182, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 184), ByShape.mark116, ByShape.mark184, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 185), ByShape.mark116, ByShape.mark185, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v44824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 186), ByShape.mark116, ByShape.mark186, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 187), ByShape.mark116, ByShape.mark187, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v44834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 188), ByShape.mark116, ByShape.mark188, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 189), ByShape.mark116, ByShape.mark189, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 116), (blockIndex 207), ByShape.mark116, ByShape.mark207, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 208), ByShape.mark116, ByShape.mark208, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5568
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5600


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 209), ByShape.mark116, ByShape.mark209, ByShape.template222,
      [(EN.Certificate.SharedKeys.v38479,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
      (EN.Certificate.SharedKeys.v44895,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 210), ByShape.mark116, ByShape.mark210, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 211), ByShape.mark116, ByShape.mark211, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 212), ByShape.mark116, ByShape.mark212, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 213), ByShape.mark116, ByShape.mark213, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 214), ByShape.mark116, ByShape.mark214, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 215), ByShape.mark116, ByShape.mark215, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 116), (blockIndex 216), ByShape.mark116, ByShape.mark216, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 217), ByShape.mark116, ByShape.mark217, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 218), ByShape.mark116, ByShape.mark218, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 219), ByShape.mark116, ByShape.mark219, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 220), ByShape.mark116, ByShape.mark220, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 221), ByShape.mark116, ByShape.mark221, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 222), ByShape.mark116, ByShape.mark222, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 223), ByShape.mark116, ByShape.mark223, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 224), ByShape.mark116, ByShape.mark224, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 225), ByShape.mark116, ByShape.mark225, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 116), (blockIndex 262), ByShape.mark116, ByShape.mark262, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 263), ByShape.mark116, ByShape.mark263, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 265), ByShape.mark116, ByShape.mark265, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 266), ByShape.mark116, ByShape.mark266, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 267), ByShape.mark116, ByShape.mark267, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33126,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 268), ByShape.mark116, ByShape.mark268, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 270), ByShape.mark116, ByShape.mark270, ByShape.template224,
       [(EN.Certificate.SharedKeys.v33159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v43942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 116), (blockIndex 271), ByShape.mark116, ByShape.mark271, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38209,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v44002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 272), ByShape.mark116, ByShape.mark272, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v43993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 274), ByShape.mark116, ByShape.mark274, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v43975,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 275), ByShape.mark116, ByShape.mark275, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v43984,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 276), ByShape.mark116, ByShape.mark276, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v44004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 277), ByShape.mark116, ByShape.mark277, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v44007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 278), ByShape.mark116, ByShape.mark278, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v44005,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 280), ByShape.mark116, ByShape.mark280, ByShape.template225,
       [(EN.Certificate.SharedKeys.v38210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v44003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove682)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5600
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5632


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 281), ByShape.mark116, ByShape.mark281, ByShape.template226,
      [(EN.Certificate.SharedKeys.v40361,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
      (EN.Certificate.SharedKeys.v44992,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 282), ByShape.mark116, ByShape.mark282, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 284), ByShape.mark116, ByShape.mark284, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 285), ByShape.mark116, ByShape.mark285, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 286), ByShape.mark116, ByShape.mark286, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44970,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 287), ByShape.mark116, ByShape.mark287, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 288), ByShape.mark116, ByShape.mark288, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v44979,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 116), (blockIndex 290), ByShape.mark116, ByShape.mark290, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44972,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 116), (blockIndex 291), ByShape.mark116, ByShape.mark291, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 292), ByShape.mark116, ByShape.mark292, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 294), ByShape.mark116, ByShape.mark294, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 295), ByShape.mark116, ByShape.mark295, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45015,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 296), ByShape.mark116, ByShape.mark296, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 297), ByShape.mark116, ByShape.mark297, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 298), ByShape.mark116, ByShape.mark298, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 299), ByShape.mark116, ByShape.mark299, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v45033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 116), (blockIndex 301), ByShape.mark116, ByShape.mark301, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 117), (blockIndex 117), ByShape.mark117, ByShape.mark117, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 117), (blockIndex 118), ByShape.mark117, ByShape.mark118, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 117), (blockIndex 120), ByShape.mark117, ByShape.mark120, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 117), (blockIndex 121), ByShape.mark117, ByShape.mark121, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 117), (blockIndex 122), ByShape.mark117, ByShape.mark122, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v43760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 117), (blockIndex 123), ByShape.mark117, ByShape.mark123, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v43761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 117), (blockIndex 124), ByShape.mark117, ByShape.mark124, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 125), ByShape.mark117, ByShape.mark125, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 126), ByShape.mark117, ByShape.mark126, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 128), ByShape.mark117, ByShape.mark128, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 117), (blockIndex 129), ByShape.mark117, ByShape.mark129, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 130), ByShape.mark117, ByShape.mark130, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 131), ByShape.mark117, ByShape.mark131, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 117), (blockIndex 132), ByShape.mark117, ByShape.mark132, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 117), (blockIndex 133), ByShape.mark117, ByShape.mark133, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5632
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5664


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 134), ByShape.mark117, ByShape.mark134, ByShape.template218,
      [(EN.Certificate.SharedKeys.v33127,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v43930,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 135), ByShape.mark117, ByShape.mark135, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33130,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 136), ByShape.mark117, ByShape.mark136, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 137), ByShape.mark117, ByShape.mark137, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 138), ByShape.mark117, ByShape.mark138, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 139), ByShape.mark117, ByShape.mark139, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 140), ByShape.mark117, ByShape.mark140, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 141), ByShape.mark117, ByShape.mark141, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 117), (blockIndex 142), ByShape.mark117, ByShape.mark142, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43974,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 143), ByShape.mark117, ByShape.mark143, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43991,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 144), ByShape.mark117, ByShape.mark144, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43992,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 145), ByShape.mark117, ByShape.mark145, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 146), ByShape.mark117, ByShape.mark146, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43983,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 147), ByShape.mark117, ByShape.mark147, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 148), ByShape.mark117, ByShape.mark148, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 149), ByShape.mark117, ByShape.mark149, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 150), ByShape.mark117, ByShape.mark150, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 151), ByShape.mark117, ByShape.mark151, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 117), (blockIndex 173), ByShape.mark117, ByShape.mark173, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove582)]⟩,
     ⟨(blockIndex 117), (blockIndex 177), ByShape.mark117, ByShape.mark177, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v44812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove582)]⟩,
     ⟨(blockIndex 117), (blockIndex 178), ByShape.mark117, ByShape.mark178, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove582)]⟩,
     ⟨(blockIndex 117), (blockIndex 179), ByShape.mark117, ByShape.mark179, ByShape.template220,
       [(EN.Certificate.SharedKeys.v38132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v44810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove582)]⟩,
     ⟨(blockIndex 117), (blockIndex 181), ByShape.mark117, ByShape.mark181, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 182), ByShape.mark117, ByShape.mark182, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 183), ByShape.mark117, ByShape.mark183, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 185), ByShape.mark117, ByShape.mark185, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v44825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 186), ByShape.mark117, ByShape.mark186, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 187), ByShape.mark117, ByShape.mark187, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v44842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 188), ByShape.mark117, ByShape.mark188, ByShape.template221,
       [(EN.Certificate.SharedKeys.v43814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v44847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove583)]⟩,
     ⟨(blockIndex 117), (blockIndex 207), ByShape.mark117, ByShape.mark207, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 117), (blockIndex 208), ByShape.mark117, ByShape.mark208, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 117), (blockIndex 209), ByShape.mark117, ByShape.mark209, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5664
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5696


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 211), ByShape.mark117, ByShape.mark211, ByShape.template222,
      [(EN.Certificate.SharedKeys.v38460,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
      (EN.Certificate.SharedKeys.v44909,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 117), (blockIndex 212), ByShape.mark117, ByShape.mark212, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove588)]⟩,
     ⟨(blockIndex 117), (blockIndex 213), ByShape.mark117, ByShape.mark213, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 117), (blockIndex 214), ByShape.mark117, ByShape.mark214, ByShape.template222,
       [(EN.Certificate.SharedKeys.v38456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v44907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove587)]⟩,
     ⟨(blockIndex 117), (blockIndex 216), ByShape.mark117, ByShape.mark216, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 217), ByShape.mark117, ByShape.mark217, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 218), ByShape.mark117, ByShape.mark218, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 220), ByShape.mark117, ByShape.mark220, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 221), ByShape.mark117, ByShape.mark221, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 222), ByShape.mark117, ByShape.mark222, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove592)]⟩,
     ⟨(blockIndex 117), (blockIndex 223), ByShape.mark117, ByShape.mark223, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43864,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44951,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 224), ByShape.mark117, ByShape.mark224, ByShape.template223,
       [(EN.Certificate.SharedKeys.v43874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v44947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove591)]⟩,
     ⟨(blockIndex 117), (blockIndex 243), ByShape.mark117, ByShape.mark243, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 117), (blockIndex 244), ByShape.mark117, ByShape.mark244, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 117), (blockIndex 245), ByShape.mark117, ByShape.mark245, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 117), (blockIndex 247), ByShape.mark117, ByShape.mark247, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 117), (blockIndex 248), ByShape.mark117, ByShape.mark248, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 117), (blockIndex 249), ByShape.mark117, ByShape.mark249, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 117), (blockIndex 250), ByShape.mark117, ByShape.mark250, ByShape.template228,
       [(EN.Certificate.SharedKeys.v38465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v44908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 117), (blockIndex 252), ByShape.mark117, ByShape.mark252, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 253), ByShape.mark117, ByShape.mark253, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 254), ByShape.mark117, ByShape.mark254, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 256), ByShape.mark117, ByShape.mark256, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 257), ByShape.mark117, ByShape.mark257, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44955,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 258), ByShape.mark117, ByShape.mark258, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 117), (blockIndex 259), ByShape.mark117, ByShape.mark259, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 117), (blockIndex 260), ByShape.mark117, ByShape.mark260, ByShape.template229,
       [(EN.Certificate.SharedKeys.v43884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove346),
       (EN.Certificate.SharedKeys.v44948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 117), (blockIndex 281), ByShape.mark117, ByShape.mark281, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 282), ByShape.mark117, ByShape.mark282, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 283), ByShape.mark117, ByShape.mark283, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 285), ByShape.mark117, ByShape.mark285, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 286), ByShape.mark117, ByShape.mark286, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44971,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5696
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives5728


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 287), ByShape.mark117, ByShape.mark287, ByShape.template226,
      [(EN.Certificate.SharedKeys.v40342,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
      (EN.Certificate.SharedKeys.v45001,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 288), ByShape.mark117, ByShape.mark288, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44980,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 117), (blockIndex 289), ByShape.mark117, ByShape.mark289, ByShape.template226,
       [(EN.Certificate.SharedKeys.v40350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v44981,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 117), (blockIndex 291), ByShape.mark117, ByShape.mark291, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 292), ByShape.mark117, ByShape.mark292, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 293), ByShape.mark117, ByShape.mark293, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 295), ByShape.mark117, ByShape.mark295, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 296), ByShape.mark117, ByShape.mark296, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 297), ByShape.mark117, ByShape.mark297, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 298), ByShape.mark117, ByShape.mark298, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 299), ByShape.mark117, ByShape.mark299, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44155,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 117), (blockIndex 300), ByShape.mark117, ByShape.mark300, ByShape.template227,
       [(EN.Certificate.SharedKeys.v44158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v45035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 120), (blockIndex 120), ByShape.mark120, ByShape.mark120, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 120), (blockIndex 121), ByShape.mark120, ByShape.mark121, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v43764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 120), (blockIndex 122), ByShape.mark120, ByShape.mark122, ByShape.template216,
       [(EN.Certificate.SharedKeys.v23643,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v43765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 120), (blockIndex 124), ByShape.mark120, ByShape.mark124, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 120), (blockIndex 125), ByShape.mark120, ByShape.mark125, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 120), (blockIndex 128), ByShape.mark120, ByShape.mark128, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 120), (blockIndex 129), ByShape.mark120, ByShape.mark129, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43789,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 120), (blockIndex 130), ByShape.mark120, ByShape.mark130, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 120), (blockIndex 131), ByShape.mark120, ByShape.mark131, ByShape.template217,
       [(EN.Certificate.SharedKeys.v32574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v43790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 120), (blockIndex 133), ByShape.mark120, ByShape.mark133, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 134), ByShape.mark120, ByShape.mark134, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 136), ByShape.mark120, ByShape.mark136, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 137), ByShape.mark120, ByShape.mark137, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33155,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 138), ByShape.mark120, ByShape.mark138, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 139), ByShape.mark120, ByShape.mark139, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 140), ByShape.mark120, ByShape.mark140, ByShape.template218,
       [(EN.Certificate.SharedKeys.v33142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v43955,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 120), (blockIndex 142), ByShape.mark120, ByShape.mark142, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43977,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 120), (blockIndex 143), ByShape.mark120, ByShape.mark143, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 120), (blockIndex 145), ByShape.mark120, ByShape.mark145, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v44004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 120), (blockIndex 146), ByShape.mark120, ByShape.mark146, ByShape.template219,
       [(EN.Certificate.SharedKeys.v38205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v43986,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove506)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives5728
end
end
end
