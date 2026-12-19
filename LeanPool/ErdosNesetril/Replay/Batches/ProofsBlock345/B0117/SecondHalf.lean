/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0117.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7904


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 252), ByShape.mark35, ByShape.mark252, ByShape.template471, [
      (EN.Certificate.SharedKeys.v14285,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 253), ByShape.mark35, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 254), ByShape.mark35, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 255), ByShape.mark35, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 256), ByShape.mark35, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 257), ByShape.mark35, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 258), ByShape.mark35, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 259), ByShape.mark35, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 260), ByShape.mark35, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 261), ByShape.mark35, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 262), ByShape.mark35, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 263), ByShape.mark35, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 35), (blockIndex 264), ByShape.mark35, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 35), (blockIndex 265), ByShape.mark35, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 266), ByShape.mark35, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 35), (blockIndex 267), ByShape.mark35, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 35), (blockIndex 268), ByShape.mark35, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 35), (blockIndex 269), ByShape.mark35, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 270), ByShape.mark35, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 35), (blockIndex 271), ByShape.mark35, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 272), ByShape.mark35, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 35), (blockIndex 273), ByShape.mark35, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 35), (blockIndex 274), ByShape.mark35, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 275), ByShape.mark35, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 35), (blockIndex 276), ByShape.mark35, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 35), (blockIndex 277), ByShape.mark35, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 35), (blockIndex 278), ByShape.mark35, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 279), ByShape.mark35, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 280), ByShape.mark35, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 281), ByShape.mark35, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 282), ByShape.mark35, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 35), (blockIndex 283), ByShape.mark35, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7904
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7936


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 284), ByShape.mark35, ByShape.mark284, ByShape.template475, [
      (EN.Certificate.SharedKeys.v14953,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 35), (blockIndex 285), ByShape.mark35, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 286), ByShape.mark35, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 35), (blockIndex 287), ByShape.mark35, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 288), ByShape.mark35, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 289), ByShape.mark35, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 35), (blockIndex 290), ByShape.mark35, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 35), (blockIndex 291), ByShape.mark35, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 292), ByShape.mark35, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 293), ByShape.mark35, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 294), ByShape.mark35, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), ByShape.mark35, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 296), ByShape.mark35, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 297), ByShape.mark35, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 298), ByShape.mark35, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), ByShape.mark35, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 300), ByShape.mark35, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 301), ByShape.mark35, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 302), ByShape.mark35, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 303), ByShape.mark35, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 304), ByShape.mark35, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 35), (blockIndex 305), ByShape.mark35, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 35), (blockIndex 306), ByShape.mark35, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 307), ByShape.mark35, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 308), ByShape.mark35, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 309), ByShape.mark35, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 35), (blockIndex 310), ByShape.mark35, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 311), ByShape.mark35, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 312), ByShape.mark35, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 313), ByShape.mark35, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 314), ByShape.mark35, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 315), ByShape.mark35, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7936
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7968


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 316), ByShape.mark35, ByShape.mark316, ByShape.template478, [
      (EN.Certificate.SharedKeys.v15194,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 35), (blockIndex 317), ByShape.mark35, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 35), (blockIndex 318), ByShape.mark35, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 35), (blockIndex 319), ByShape.mark35, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 35), (blockIndex 320), ByShape.mark35, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 35), (blockIndex 321), ByShape.mark35, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 35), (blockIndex 322), ByShape.mark35, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 35), (blockIndex 323), ByShape.mark35, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 35), (blockIndex 324), ByShape.mark35, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 35), (blockIndex 325), ByShape.mark35, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 35), (blockIndex 326), ByShape.mark35, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 35), (blockIndex 327), ByShape.mark35, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 35), (blockIndex 328), ByShape.mark35, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 329), ByShape.mark35, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 35), (blockIndex 330), ByShape.mark35, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 331), ByShape.mark35, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 332), ByShape.mark35, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 333), ByShape.mark35, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 334), ByShape.mark35, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 35), (blockIndex 335), ByShape.mark35, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 336), ByShape.mark35, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 35), (blockIndex 337), ByShape.mark35, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 35), (blockIndex 338), ByShape.mark35, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), ByShape.mark36, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), ByShape.mark36, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 38), ByShape.mark36, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 39), ByShape.mark36, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 40), ByShape.mark36, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 41), ByShape.mark36, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 42), ByShape.mark36, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 36), (blockIndex 43), ByShape.mark36, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 36), (blockIndex 44), ByShape.mark36, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7968
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8000


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 45), ByShape.mark36, ByShape.mark45, ByShape.template482, [
      (EN.Certificate.SharedKeys.v17390,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
      (EN.Certificate.SharedKeys.v25426,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 36), (blockIndex 46), ByShape.mark36, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 47), ByShape.mark36, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 48), ByShape.mark36, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 49), ByShape.mark36, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 36), (blockIndex 50), ByShape.mark36, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 51), ByShape.mark36, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 52), ByShape.mark36, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 53), ByShape.mark36, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 36), (blockIndex 54), ByShape.mark36, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 55), ByShape.mark36, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 36), (blockIndex 56), ByShape.mark36, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), ByShape.mark36, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 58), ByShape.mark36, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), ByShape.mark36, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), ByShape.mark36, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), ByShape.mark36, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), ByShape.mark36, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), ByShape.mark36, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), ByShape.mark36, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), ByShape.mark36, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), ByShape.mark36, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), ByShape.mark36, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), ByShape.mark36, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), ByShape.mark36, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), ByShape.mark36, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), ByShape.mark36, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), ByShape.mark36, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), ByShape.mark36, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), ByShape.mark36, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), ByShape.mark36, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), ByShape.mark36, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8032


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 77), ByShape.mark36, ByShape.mark77, ByShape.template486, [
      (EN.Certificate.SharedKeys.v18703,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
      (EN.Certificate.SharedKeys.v28432,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 78), ByShape.mark36, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 36), (blockIndex 79), ByShape.mark36, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 80), ByShape.mark36, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 81), ByShape.mark36, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 82), ByShape.mark36, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 83), ByShape.mark36, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 84), ByShape.mark36, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 36), (blockIndex 85), ByShape.mark36, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 36), (blockIndex 86), ByShape.mark36, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 36), (blockIndex 87), ByShape.mark36, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 88), ByShape.mark36, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 36), (blockIndex 89), ByShape.mark36, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 90), ByShape.mark36, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 91), ByShape.mark36, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 92), ByShape.mark36, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 93), ByShape.mark36, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 94), ByShape.mark36, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 95), ByShape.mark36, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 96), ByShape.mark36, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 97), ByShape.mark36, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 98), ByShape.mark36, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 99), ByShape.mark36, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 100), ByShape.mark36, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 101), ByShape.mark36, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 102), ByShape.mark36, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 103), ByShape.mark36, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 36), (blockIndex 104), ByShape.mark36, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 105), ByShape.mark36, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 106), ByShape.mark36, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 107), ByShape.mark36, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 108), ByShape.mark36, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8032
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8064


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 109), ByShape.mark36, ByShape.mark109, ByShape.template490, [
      (EN.Certificate.SharedKeys.v19567,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v29157,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 110), ByShape.mark36, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 111), ByShape.mark36, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 112), ByShape.mark36, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 36), (blockIndex 113), ByShape.mark36, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 114), ByShape.mark36, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 115), ByShape.mark36, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 116), ByShape.mark36, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 117), ByShape.mark36, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 118), ByShape.mark36, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 119), ByShape.mark36, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 120), ByShape.mark36, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 121), ByShape.mark36, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 36), (blockIndex 122), ByShape.mark36, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 123), ByShape.mark36, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 124), ByShape.mark36, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 125), ByShape.mark36, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 126), ByShape.mark36, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 127), ByShape.mark36, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 128), ByShape.mark36, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 129), ByShape.mark36, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 130), ByShape.mark36, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 131), ByShape.mark36, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 36), (blockIndex 132), ByShape.mark36, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 133), ByShape.mark36, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 134), ByShape.mark36, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 135), ByShape.mark36, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 136), ByShape.mark36, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 137), ByShape.mark36, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 138), ByShape.mark36, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 139), ByShape.mark36, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 36), (blockIndex 140), ByShape.mark36, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8064
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8096


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 141), ByShape.mark36, ByShape.mark141, ByShape.template494, [
      (EN.Certificate.SharedKeys.v23287,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
      (EN.Certificate.SharedKeys.v31780,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 142), ByShape.mark36, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 143), ByShape.mark36, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 144), ByShape.mark36, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 145), ByShape.mark36, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 146), ByShape.mark36, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 147), ByShape.mark36, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 148), ByShape.mark36, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 149), ByShape.mark36, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 150), ByShape.mark36, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 36), (blockIndex 151), ByShape.mark36, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 152), ByShape.mark36, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 153), ByShape.mark36, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 154), ByShape.mark36, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 155), ByShape.mark36, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 156), ByShape.mark36, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 36), (blockIndex 157), ByShape.mark36, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 36), (blockIndex 158), ByShape.mark36, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 36), (blockIndex 159), ByShape.mark36, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 36), (blockIndex 160), ByShape.mark36, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 36), (blockIndex 161), ByShape.mark36, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 162), ByShape.mark36, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 163), ByShape.mark36, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 164), ByShape.mark36, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 165), ByShape.mark36, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 166), ByShape.mark36, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 167), ByShape.mark36, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 36), (blockIndex 168), ByShape.mark36, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 36), (blockIndex 169), ByShape.mark36, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 36), (blockIndex 170), ByShape.mark36, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 36), (blockIndex 171), ByShape.mark36, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 36), (blockIndex 172), ByShape.mark36, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8096
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8128


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 173), ByShape.mark36, ByShape.mark173, ByShape.template498, [
      (EN.Certificate.SharedKeys.v21874,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
      (EN.Certificate.SharedKeys.v32219,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 174), ByShape.mark36, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 175), ByShape.mark36, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 176), ByShape.mark36, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 177), ByShape.mark36, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 178), ByShape.mark36, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 179), ByShape.mark36, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 180), ByShape.mark36, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 181), ByShape.mark36, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 182), ByShape.mark36, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 183), ByShape.mark36, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 184), ByShape.mark36, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 36), (blockIndex 185), ByShape.mark36, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 186), ByShape.mark36, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 36), (blockIndex 187), ByShape.mark36, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 188), ByShape.mark36, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 189), ByShape.mark36, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 190), ByShape.mark36, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 191), ByShape.mark36, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 192), ByShape.mark36, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 193), ByShape.mark36, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 194), ByShape.mark36, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 195), ByShape.mark36, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 36), (blockIndex 196), ByShape.mark36, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 197), ByShape.mark36, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 198), ByShape.mark36, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 199), ByShape.mark36, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 200), ByShape.mark36, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 201), ByShape.mark36, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 202), ByShape.mark36, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 203), ByShape.mark36, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 36), (blockIndex 204), ByShape.mark36, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8128
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8160


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 205), ByShape.mark36, ByShape.mark205, ByShape.template501, [
      (EN.Certificate.SharedKeys.v24371,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
      (EN.Certificate.SharedKeys.v32796,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 206), ByShape.mark36, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 207), ByShape.mark36, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 208), ByShape.mark36, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 209), ByShape.mark36, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 210), ByShape.mark36, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 211), ByShape.mark36, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 212), ByShape.mark36, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 213), ByShape.mark36, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 214), ByShape.mark36, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 36), (blockIndex 215), ByShape.mark36, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 216), ByShape.mark36, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 217), ByShape.mark36, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 218), ByShape.mark36, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 219), ByShape.mark36, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 220), ByShape.mark36, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 221), ByShape.mark36, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 222), ByShape.mark36, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 223), ByShape.mark36, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 36), (blockIndex 224), ByShape.mark36, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 225), ByShape.mark36, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 226), ByShape.mark36, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 227), ByShape.mark36, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 228), ByShape.mark36, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 36), (blockIndex 229), ByShape.mark36, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 230), ByShape.mark36, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 231), ByShape.mark36, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 232), ByShape.mark36, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 36), (blockIndex 233), ByShape.mark36, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 36), (blockIndex 234), ByShape.mark36, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 235), ByShape.mark36, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 236), ByShape.mark36, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8160
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8192


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 237), ByShape.mark36, ByShape.mark237, ByShape.template504, [
      (EN.Certificate.SharedKeys.v25952,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v33303,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 238), ByShape.mark36, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 239), ByShape.mark36, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 240), ByShape.mark36, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 241), ByShape.mark36, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 242), ByShape.mark36, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 243), ByShape.mark36, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 36), (blockIndex 244), ByShape.mark36, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 245), ByShape.mark36, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 246), ByShape.mark36, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 247), ByShape.mark36, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 248), ByShape.mark36, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 36), (blockIndex 249), ByShape.mark36, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 250), ByShape.mark36, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 251), ByShape.mark36, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 252), ByShape.mark36, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 253), ByShape.mark36, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 36), (blockIndex 254), ByShape.mark36, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 36), (blockIndex 255), ByShape.mark36, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 256), ByShape.mark36, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 257), ByShape.mark36, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 258), ByShape.mark36, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 259), ByShape.mark36, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 260), ByShape.mark36, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 261), ByShape.mark36, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 262), ByShape.mark36, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 263), ByShape.mark36, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 264), ByShape.mark36, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 265), ByShape.mark36, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 266), ByShape.mark36, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 267), ByShape.mark36, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 268), ByShape.mark36, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8192
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0123 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8224


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 269), ByShape.mark36, ByShape.mark269, ByShape.template507, [
      (EN.Certificate.SharedKeys.v27030,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v33953,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 270), ByShape.mark36, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 271), ByShape.mark36, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 36), (blockIndex 272), ByShape.mark36, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 273), ByShape.mark36, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 36), (blockIndex 274), ByShape.mark36, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 275), ByShape.mark36, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 276), ByShape.mark36, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 277), ByShape.mark36, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 278), ByShape.mark36, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 279), ByShape.mark36, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 280), ByShape.mark36, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 281), ByShape.mark36, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 282), ByShape.mark36, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 283), ByShape.mark36, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 284), ByShape.mark36, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 285), ByShape.mark36, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 36), (blockIndex 286), ByShape.mark36, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 287), ByShape.mark36, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 288), ByShape.mark36, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 36), (blockIndex 289), ByShape.mark36, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 290), ByShape.mark36, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 291), ByShape.mark36, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 292), ByShape.mark36, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 36), (blockIndex 293), ByShape.mark36, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 36), (blockIndex 294), ByShape.mark36, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 36), (blockIndex 295), ByShape.mark36, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 296), ByShape.mark36, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 297), ByShape.mark36, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 298), ByShape.mark36, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 299), ByShape.mark36, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 300), ByShape.mark36, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8224
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8256


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 301), ByShape.mark36, ByShape.mark301, ByShape.template510, [
      (EN.Certificate.SharedKeys.v30584,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
      (EN.Certificate.SharedKeys.v34103,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 302), ByShape.mark36, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 303), ByShape.mark36, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 304), ByShape.mark36, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 36), (blockIndex 305), ByShape.mark36, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 306), ByShape.mark36, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 307), ByShape.mark36, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 308), ByShape.mark36, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 309), ByShape.mark36, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 310), ByShape.mark36, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 311), ByShape.mark36, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 312), ByShape.mark36, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 313), ByShape.mark36, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 314), ByShape.mark36, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 315), ByShape.mark36, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 36), (blockIndex 316), ByShape.mark36, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 317), ByShape.mark36, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 318), ByShape.mark36, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 319), ByShape.mark36, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 320), ByShape.mark36, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 321), ByShape.mark36, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 322), ByShape.mark36, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 323), ByShape.mark36, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 324), ByShape.mark36, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 325), ByShape.mark36, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 326), ByShape.mark36, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 36), (blockIndex 327), ByShape.mark36, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 328), ByShape.mark36, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 329), ByShape.mark36, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 330), ByShape.mark36, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 331), ByShape.mark36, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 332), ByShape.mark36, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8256
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8288


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 333), ByShape.mark36, ByShape.mark333, ByShape.template513, [
      (EN.Certificate.SharedKeys.v31122,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
      (EN.Certificate.SharedKeys.v34375,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 334), ByShape.mark36, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 335), ByShape.mark36, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 336), ByShape.mark36, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 337), ByShape.mark36, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 36), (blockIndex 338), ByShape.mark36, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), ByShape.mark37, ByShape.mark37, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), ByShape.mark37, ByShape.mark38, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 39), ByShape.mark37, ByShape.mark39, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 40), ByShape.mark37, ByShape.mark40, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), ByShape.mark37, ByShape.mark41, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 37), (blockIndex 42), ByShape.mark37, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 43), ByShape.mark37, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 44), ByShape.mark37, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 37), (blockIndex 45), ByShape.mark37, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 37), (blockIndex 46), ByShape.mark37, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 47), ByShape.mark37, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 48), ByShape.mark37, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 49), ByShape.mark37, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 50), ByShape.mark37, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 51), ByShape.mark37, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 52), ByShape.mark37, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 53), ByShape.mark37, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 54), ByShape.mark37, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 55), ByShape.mark37, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 56), ByShape.mark37, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 57), ByShape.mark37, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 58), ByShape.mark37, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 59), ByShape.mark37, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), ByShape.mark37, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 37), (blockIndex 61), ByShape.mark37, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), ByShape.mark37, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8288
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8320


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 63), ByShape.mark37, ByShape.mark63, ByShape.template47, [
      (EN.Certificate.SharedKeys.v19981,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
      (EN.Certificate.SharedKeys.v28035,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), ByShape.mark37, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), ByShape.mark37, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), ByShape.mark37, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), ByShape.mark37, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), ByShape.mark37, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), ByShape.mark37, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), ByShape.mark37, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), ByShape.mark37, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), ByShape.mark37, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), ByShape.mark37, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), ByShape.mark37, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 75), ByShape.mark37, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), ByShape.mark37, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), ByShape.mark37, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 78), ByShape.mark37, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), ByShape.mark37, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), ByShape.mark37, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), ByShape.mark37, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 82), ByShape.mark37, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), ByShape.mark37, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 84), ByShape.mark37, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 85), ByShape.mark37, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 86), ByShape.mark37, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 87), ByShape.mark37, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), ByShape.mark37, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 89), ByShape.mark37, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 90), ByShape.mark37, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 91), ByShape.mark37, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 92), ByShape.mark37, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 93), ByShape.mark37, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 94), ByShape.mark37, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8320
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8352


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 95), ByShape.mark37, ByShape.mark95, ByShape.template50, [
      (EN.Certificate.SharedKeys.v07888,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 96), ByShape.mark37, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 97), ByShape.mark37, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 98), ByShape.mark37, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 99), ByShape.mark37, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 100), ByShape.mark37, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 101), ByShape.mark37, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 102), ByShape.mark37, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 103), ByShape.mark37, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 37), (blockIndex 104), ByShape.mark37, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 105), ByShape.mark37, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 37), (blockIndex 106), ByShape.mark37, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 107), ByShape.mark37, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 108), ByShape.mark37, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 37), (blockIndex 109), ByShape.mark37, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 37), (blockIndex 110), ByShape.mark37, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 111), ByShape.mark37, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 112), ByShape.mark37, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 37), (blockIndex 113), ByShape.mark37, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 37), (blockIndex 114), ByShape.mark37, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 37), (blockIndex 115), ByShape.mark37, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 37), (blockIndex 116), ByShape.mark37, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 37), (blockIndex 117), ByShape.mark37, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 37), (blockIndex 118), ByShape.mark37, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 37), (blockIndex 119), ByShape.mark37, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 37), (blockIndex 120), ByShape.mark37, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 37), (blockIndex 121), ByShape.mark37, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 37), (blockIndex 122), ByShape.mark37, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 123), ByShape.mark37, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 124), ByShape.mark37, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 125), ByShape.mark37, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 126), ByShape.mark37, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8352
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8384


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 127), ByShape.mark37, ByShape.mark127, ByShape.template54, [
      (EN.Certificate.SharedKeys.v20724,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
      (EN.Certificate.SharedKeys.v30152,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 128), ByShape.mark37, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 129), ByShape.mark37, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 130), ByShape.mark37, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 131), ByShape.mark37, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 37), (blockIndex 132), ByShape.mark37, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 133), ByShape.mark37, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 134), ByShape.mark37, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 135), ByShape.mark37, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 136), ByShape.mark37, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 137), ByShape.mark37, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 138), ByShape.mark37, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 139), ByShape.mark37, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 140), ByShape.mark37, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 37), (blockIndex 141), ByShape.mark37, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 142), ByShape.mark37, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 143), ByShape.mark37, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 144), ByShape.mark37, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 145), ByShape.mark37, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 146), ByShape.mark37, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 147), ByShape.mark37, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 148), ByShape.mark37, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 149), ByShape.mark37, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 150), ByShape.mark37, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 37), (blockIndex 151), ByShape.mark37, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 152), ByShape.mark37, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 153), ByShape.mark37, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 154), ByShape.mark37, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 155), ByShape.mark37, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 156), ByShape.mark37, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 157), ByShape.mark37, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 158), ByShape.mark37, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8384
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8416


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 159), ByShape.mark37, ByShape.mark159, ByShape.template57, [
      (EN.Certificate.SharedKeys.v23987,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v34113,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 160), ByShape.mark37, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 37), (blockIndex 161), ByShape.mark37, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 162), ByShape.mark37, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 163), ByShape.mark37, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 164), ByShape.mark37, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 165), ByShape.mark37, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 166), ByShape.mark37, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 167), ByShape.mark37, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 168), ByShape.mark37, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 169), ByShape.mark37, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 170), ByShape.mark37, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 171), ByShape.mark37, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 37), (blockIndex 172), ByShape.mark37, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 37), (blockIndex 173), ByShape.mark37, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 174), ByShape.mark37, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 37), (blockIndex 175), ByShape.mark37, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 176), ByShape.mark37, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 37), (blockIndex 177), ByShape.mark37, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 178), ByShape.mark37, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 179), ByShape.mark37, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 180), ByShape.mark37, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 37), (blockIndex 181), ByShape.mark37, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 182), ByShape.mark37, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 37), (blockIndex 183), ByShape.mark37, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 184), ByShape.mark37, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 37), (blockIndex 185), ByShape.mark37, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 186), ByShape.mark37, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 37), (blockIndex 187), ByShape.mark37, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 188), ByShape.mark37, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 189), ByShape.mark37, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 190), ByShape.mark37, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8416
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8448


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 191), ByShape.mark37, ByShape.mark191, ByShape.template61, [
      (EN.Certificate.SharedKeys.v25019,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
      (EN.Certificate.SharedKeys.v35088,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 192), ByShape.mark37, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 193), ByShape.mark37, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 194), ByShape.mark37, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 195), ByShape.mark37, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 37), (blockIndex 196), ByShape.mark37, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 197), ByShape.mark37, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 198), ByShape.mark37, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 199), ByShape.mark37, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 200), ByShape.mark37, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 201), ByShape.mark37, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 202), ByShape.mark37, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 203), ByShape.mark37, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 204), ByShape.mark37, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 37), (blockIndex 205), ByShape.mark37, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 206), ByShape.mark37, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 207), ByShape.mark37, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 208), ByShape.mark37, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 209), ByShape.mark37, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 210), ByShape.mark37, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 211), ByShape.mark37, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 212), ByShape.mark37, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 213), ByShape.mark37, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 214), ByShape.mark37, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 37), (blockIndex 215), ByShape.mark37, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 216), ByShape.mark37, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 217), ByShape.mark37, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 218), ByShape.mark37, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 219), ByShape.mark37, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 220), ByShape.mark37, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 221), ByShape.mark37, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 222), ByShape.mark37, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8448
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8480


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 223), ByShape.mark37, ByShape.mark223, ByShape.template64, [
      (EN.Certificate.SharedKeys.v27888,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v35781,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 37), (blockIndex 224), ByShape.mark37, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 225), ByShape.mark37, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 226), ByShape.mark37, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 227), ByShape.mark37, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 228), ByShape.mark37, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 229), ByShape.mark37, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 230), ByShape.mark37, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 231), ByShape.mark37, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 232), ByShape.mark37, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 233), ByShape.mark37, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 37), (blockIndex 234), ByShape.mark37, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 235), ByShape.mark37, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 236), ByShape.mark37, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 237), ByShape.mark37, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 238), ByShape.mark37, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 239), ByShape.mark37, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 240), ByShape.mark37, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 241), ByShape.mark37, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 242), ByShape.mark37, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 243), ByShape.mark37, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 37), (blockIndex 244), ByShape.mark37, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 245), ByShape.mark37, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 246), ByShape.mark37, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 247), ByShape.mark37, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 248), ByShape.mark37, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 249), ByShape.mark37, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 250), ByShape.mark37, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 251), ByShape.mark37, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 252), ByShape.mark37, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 253), ByShape.mark37, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 37), (blockIndex 254), ByShape.mark37, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8480
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8512


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 255), ByShape.mark37, ByShape.mark255, ByShape.template68, [
      (EN.Certificate.SharedKeys.v29754,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
      (EN.Certificate.SharedKeys.v36165,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 256), ByShape.mark37, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 257), ByShape.mark37, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 258), ByShape.mark37, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 259), ByShape.mark37, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 260), ByShape.mark37, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 261), ByShape.mark37, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 262), ByShape.mark37, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 263), ByShape.mark37, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 37), (blockIndex 264), ByShape.mark37, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 265), ByShape.mark37, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 266), ByShape.mark37, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 267), ByShape.mark37, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 268), ByShape.mark37, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 269), ByShape.mark37, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 270), ByShape.mark37, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 271), ByShape.mark37, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 272), ByShape.mark37, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 273), ByShape.mark37, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 37), (blockIndex 274), ByShape.mark37, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 275), ByShape.mark37, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 276), ByShape.mark37, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 277), ByShape.mark37, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 278), ByShape.mark37, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 279), ByShape.mark37, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 280), ByShape.mark37, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 281), ByShape.mark37, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 282), ByShape.mark37, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 283), ByShape.mark37, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 37), (blockIndex 284), ByShape.mark37, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 285), ByShape.mark37, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 286), ByShape.mark37, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8512
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8544


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 287), ByShape.mark37, ByShape.mark287, ByShape.template39, [
      (EN.Certificate.SharedKeys.v30149,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
      (EN.Certificate.SharedKeys.v36347,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 288), ByShape.mark37, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 289), ByShape.mark37, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 290), ByShape.mark37, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 291), ByShape.mark37, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 292), ByShape.mark37, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 293), ByShape.mark37, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 294), ByShape.mark37, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 37), (blockIndex 295), ByShape.mark37, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 296), ByShape.mark37, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 297), ByShape.mark37, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 298), ByShape.mark37, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 299), ByShape.mark37, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 300), ByShape.mark37, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 301), ByShape.mark37, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 302), ByShape.mark37, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 303), ByShape.mark37, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 304), ByShape.mark37, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 37), (blockIndex 305), ByShape.mark37, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 306), ByShape.mark37, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 307), ByShape.mark37, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 308), ByShape.mark37, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 309), ByShape.mark37, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 310), ByShape.mark37, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 311), ByShape.mark37, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 312), ByShape.mark37, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 313), ByShape.mark37, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 314), ByShape.mark37, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 315), ByShape.mark37, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 37), (blockIndex 316), ByShape.mark37, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 317), ByShape.mark37, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 318), ByShape.mark37, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8544
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8576


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 319), ByShape.mark37, ByShape.mark319, ByShape.template42, [
      (EN.Certificate.SharedKeys.v34107,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
      (EN.Certificate.SharedKeys.v36590,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 320), ByShape.mark37, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 321), ByShape.mark37, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 322), ByShape.mark37, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 323), ByShape.mark37, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 324), ByShape.mark37, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 325), ByShape.mark37, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 326), ByShape.mark37, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 37), (blockIndex 327), ByShape.mark37, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 328), ByShape.mark37, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 329), ByShape.mark37, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 330), ByShape.mark37, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 331), ByShape.mark37, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 332), ByShape.mark37, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 333), ByShape.mark37, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 334), ByShape.mark37, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 335), ByShape.mark37, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 336), ByShape.mark37, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 337), ByShape.mark37, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 37), (blockIndex 338), ByShape.mark37, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), ByShape.mark38, ByShape.mark38, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), ByShape.mark38, ByShape.mark39, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 40), ByShape.mark38, ByShape.mark40, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 41), ByShape.mark38, ByShape.mark41, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 38), (blockIndex 42), ByShape.mark38, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 43), ByShape.mark38, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 44), ByShape.mark38, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 38), (blockIndex 45), ByShape.mark38, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 38), (blockIndex 46), ByShape.mark38, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 47), ByShape.mark38, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 48), ByShape.mark38, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 49), ByShape.mark38, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8576
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8608


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 50), ByShape.mark38, ByShape.mark50, ByShape.template45, [
      (EN.Certificate.SharedKeys.v07920,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 51), ByShape.mark38, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 52), ByShape.mark38, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 53), ByShape.mark38, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 54), ByShape.mark38, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 55), ByShape.mark38, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 56), ByShape.mark38, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 57), ByShape.mark38, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 58), ByShape.mark38, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 59), ByShape.mark38, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), ByShape.mark38, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), ByShape.mark38, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), ByShape.mark38, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), ByShape.mark38, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), ByShape.mark38, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), ByShape.mark38, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), ByShape.mark38, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), ByShape.mark38, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 68), ByShape.mark38, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), ByShape.mark38, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v28038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 70), ByShape.mark38, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), ByShape.mark38, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), ByShape.mark38, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), ByShape.mark38, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), ByShape.mark38, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), ByShape.mark38, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), ByShape.mark38, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), ByShape.mark38, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 78), ByShape.mark38, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 38), (blockIndex 79), ByShape.mark38, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 80), ByShape.mark38, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 81), ByShape.mark38, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8608
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8640


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 82), ByShape.mark38, ByShape.mark82, ByShape.template49, [
      (EN.Certificate.SharedKeys.v20611,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
      (EN.Certificate.SharedKeys.v29586,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 83), ByShape.mark38, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 84), ByShape.mark38, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 85), ByShape.mark38, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 86), ByShape.mark38, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 87), ByShape.mark38, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 88), ByShape.mark38, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 89), ByShape.mark38, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 90), ByShape.mark38, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 91), ByShape.mark38, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 92), ByShape.mark38, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 93), ByShape.mark38, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 94), ByShape.mark38, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 95), ByShape.mark38, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 96), ByShape.mark38, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 97), ByShape.mark38, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 98), ByShape.mark38, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 99), ByShape.mark38, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 100), ByShape.mark38, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 101), ByShape.mark38, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 102), ByShape.mark38, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 103), ByShape.mark38, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 38), (blockIndex 104), ByShape.mark38, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 105), ByShape.mark38, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 106), ByShape.mark38, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 38), (blockIndex 107), ByShape.mark38, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 108), ByShape.mark38, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 109), ByShape.mark38, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 110), ByShape.mark38, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 111), ByShape.mark38, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 112), ByShape.mark38, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 38), (blockIndex 113), ByShape.mark38, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8640
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8672


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 114), ByShape.mark38, ByShape.mark114, ByShape.template53, [
      (EN.Certificate.SharedKeys.v20539,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
      (EN.Certificate.SharedKeys.v30042,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 115), ByShape.mark38, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 116), ByShape.mark38, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), ByShape.mark38, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 118), ByShape.mark38, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 119), ByShape.mark38, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 38), (blockIndex 120), ByShape.mark38, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), ByShape.mark38, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), ByShape.mark38, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 123), ByShape.mark38, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), ByShape.mark38, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), ByShape.mark38, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 126), ByShape.mark38, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 127), ByShape.mark38, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), ByShape.mark38, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 129), ByShape.mark38, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), ByShape.mark38, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), ByShape.mark38, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 38), (blockIndex 132), ByShape.mark38, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), ByShape.mark38, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), ByShape.mark38, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 135), ByShape.mark38, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), ByShape.mark38, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 137), ByShape.mark38, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 138), ByShape.mark38, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), ByShape.mark38, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), ByShape.mark38, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 38), (blockIndex 141), ByShape.mark38, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), ByShape.mark38, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), ByShape.mark38, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 144), ByShape.mark38, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 145), ByShape.mark38, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8672
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8704


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 146), ByShape.mark38, ByShape.mark146, ByShape.template56, [
      (EN.Certificate.SharedKeys.v23882,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
      (EN.Certificate.SharedKeys.v33769,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 147), ByShape.mark38, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), ByShape.mark38, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), ByShape.mark38, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), ByShape.mark38, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 38), (blockIndex 151), ByShape.mark38, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 152), ByShape.mark38, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 153), ByShape.mark38, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 154), ByShape.mark38, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 155), ByShape.mark38, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 156), ByShape.mark38, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 157), ByShape.mark38, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 158), ByShape.mark38, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 159), ByShape.mark38, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 160), ByShape.mark38, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 38), (blockIndex 161), ByShape.mark38, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 162), ByShape.mark38, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 163), ByShape.mark38, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 164), ByShape.mark38, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 165), ByShape.mark38, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 166), ByShape.mark38, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 167), ByShape.mark38, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 168), ByShape.mark38, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 169), ByShape.mark38, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 170), ByShape.mark38, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 171), ByShape.mark38, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 38), (blockIndex 172), ByShape.mark38, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 38), (blockIndex 173), ByShape.mark38, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 174), ByShape.mark38, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 38), (blockIndex 175), ByShape.mark38, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 176), ByShape.mark38, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 38), (blockIndex 177), ByShape.mark38, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8704
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8736


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 178), ByShape.mark38, ByShape.mark178, ByShape.template59, [
      (EN.Certificate.SharedKeys.v07925,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 179), ByShape.mark38, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 180), ByShape.mark38, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 38), (blockIndex 181), ByShape.mark38, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 182), ByShape.mark38, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 38), (blockIndex 183), ByShape.mark38, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 184), ByShape.mark38, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 38), (blockIndex 185), ByShape.mark38, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 186), ByShape.mark38, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 38), (blockIndex 187), ByShape.mark38, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 188), ByShape.mark38, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 189), ByShape.mark38, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 190), ByShape.mark38, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 191), ByShape.mark38, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 192), ByShape.mark38, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 193), ByShape.mark38, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 194), ByShape.mark38, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 195), ByShape.mark38, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 38), (blockIndex 196), ByShape.mark38, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 197), ByShape.mark38, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 198), ByShape.mark38, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 199), ByShape.mark38, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 200), ByShape.mark38, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 201), ByShape.mark38, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 202), ByShape.mark38, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 203), ByShape.mark38, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 204), ByShape.mark38, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 38), (blockIndex 205), ByShape.mark38, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 206), ByShape.mark38, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 207), ByShape.mark38, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 208), ByShape.mark38, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 209), ByShape.mark38, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8736
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8768


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 210), ByShape.mark38, ByShape.mark210, ByShape.template63, [
      (EN.Certificate.SharedKeys.v25542,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
      (EN.Certificate.SharedKeys.v35417,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 211), ByShape.mark38, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 212), ByShape.mark38, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 213), ByShape.mark38, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 214), ByShape.mark38, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 38), (blockIndex 215), ByShape.mark38, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 216), ByShape.mark38, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 217), ByShape.mark38, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 218), ByShape.mark38, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 219), ByShape.mark38, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 220), ByShape.mark38, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 221), ByShape.mark38, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 222), ByShape.mark38, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 223), ByShape.mark38, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 38), (blockIndex 224), ByShape.mark38, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 225), ByShape.mark38, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 226), ByShape.mark38, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 227), ByShape.mark38, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 228), ByShape.mark38, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 38), (blockIndex 229), ByShape.mark38, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 230), ByShape.mark38, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 231), ByShape.mark38, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 38), (blockIndex 232), ByShape.mark38, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 38), (blockIndex 233), ByShape.mark38, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 38), (blockIndex 234), ByShape.mark38, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 235), ByShape.mark38, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 236), ByShape.mark38, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 237), ByShape.mark38, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 238), ByShape.mark38, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 239), ByShape.mark38, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 240), ByShape.mark38, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 241), ByShape.mark38, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8768
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8800


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 242), ByShape.mark38, ByShape.mark242, ByShape.template66, [
      (EN.Certificate.SharedKeys.v29289,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v36049,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 243), ByShape.mark38, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 38), (blockIndex 244), ByShape.mark38, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 245), ByShape.mark38, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 246), ByShape.mark38, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 247), ByShape.mark38, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 248), ByShape.mark38, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 38), (blockIndex 249), ByShape.mark38, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 250), ByShape.mark38, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 251), ByShape.mark38, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 252), ByShape.mark38, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 38), (blockIndex 253), ByShape.mark38, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 38), (blockIndex 254), ByShape.mark38, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 38), (blockIndex 255), ByShape.mark38, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 256), ByShape.mark38, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 257), ByShape.mark38, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 258), ByShape.mark38, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 259), ByShape.mark38, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 260), ByShape.mark38, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 261), ByShape.mark38, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 262), ByShape.mark38, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 263), ByShape.mark38, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 38), (blockIndex 264), ByShape.mark38, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 38), (blockIndex 265), ByShape.mark38, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 266), ByShape.mark38, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 38), (blockIndex 267), ByShape.mark38, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 268), ByShape.mark38, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 269), ByShape.mark38, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 270), ByShape.mark38, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 271), ByShape.mark38, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 272), ByShape.mark38, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 38), (blockIndex 273), ByShape.mark38, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8800
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8832


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 274), ByShape.mark38, ByShape.mark274, ByShape.template38, [
      (EN.Certificate.SharedKeys.v30026,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
      (EN.Certificate.SharedKeys.v36284,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 275), ByShape.mark38, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 276), ByShape.mark38, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 277), ByShape.mark38, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 278), ByShape.mark38, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 279), ByShape.mark38, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 280), ByShape.mark38, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 281), ByShape.mark38, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 282), ByShape.mark38, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 283), ByShape.mark38, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 38), (blockIndex 284), ByShape.mark38, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 38), (blockIndex 285), ByShape.mark38, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 286), ByShape.mark38, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 38), (blockIndex 287), ByShape.mark38, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 288), ByShape.mark38, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 289), ByShape.mark38, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 290), ByShape.mark38, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 291), ByShape.mark38, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 292), ByShape.mark38, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 293), ByShape.mark38, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 294), ByShape.mark38, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 38), (blockIndex 295), ByShape.mark38, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 296), ByShape.mark38, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 297), ByShape.mark38, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 298), ByShape.mark38, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 299), ByShape.mark38, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 300), ByShape.mark38, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 301), ByShape.mark38, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 302), ByShape.mark38, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 303), ByShape.mark38, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 304), ByShape.mark38, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 38), (blockIndex 305), ByShape.mark38, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8832
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8864


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 306), ByShape.mark38, ByShape.mark306, ByShape.template41, [
      (EN.Certificate.SharedKeys.v33765,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
      (EN.Certificate.SharedKeys.v36536,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 307), ByShape.mark38, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 308), ByShape.mark38, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 309), ByShape.mark38, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 310), ByShape.mark38, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 311), ByShape.mark38, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 312), ByShape.mark38, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 313), ByShape.mark38, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 314), ByShape.mark38, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 315), ByShape.mark38, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 38), (blockIndex 316), ByShape.mark38, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 317), ByShape.mark38, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 318), ByShape.mark38, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 319), ByShape.mark38, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 320), ByShape.mark38, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 321), ByShape.mark38, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 322), ByShape.mark38, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 38), (blockIndex 323), ByShape.mark38, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 324), ByShape.mark38, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 325), ByShape.mark38, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 326), ByShape.mark38, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 38), (blockIndex 327), ByShape.mark38, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 328), ByShape.mark38, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 329), ByShape.mark38, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 330), ByShape.mark38, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 331), ByShape.mark38, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 332), ByShape.mark38, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 333), ByShape.mark38, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 334), ByShape.mark38, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 38), (blockIndex 335), ByShape.mark38, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 336), ByShape.mark38, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 38), (blockIndex 337), ByShape.mark38, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8864
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8896


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 338), ByShape.mark38, ByShape.mark338, ByShape.template43, [
      (EN.Certificate.SharedKeys.v34323,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
      (EN.Certificate.SharedKeys.v36653,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), ByShape.mark39, ByShape.mark39, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 39), (blockIndex 40), ByShape.mark39, ByShape.mark40, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 39), (blockIndex 41), ByShape.mark39, ByShape.mark41, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 39), (blockIndex 42), ByShape.mark39, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 39), (blockIndex 43), ByShape.mark39, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 39), (blockIndex 44), ByShape.mark39, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 39), (blockIndex 45), ByShape.mark39, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 39), (blockIndex 46), ByShape.mark39, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 47), ByShape.mark39, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 48), ByShape.mark39, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 49), ByShape.mark39, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 50), ByShape.mark39, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 51), ByShape.mark39, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 52), ByShape.mark39, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 53), ByShape.mark39, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 54), ByShape.mark39, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 55), ByShape.mark39, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 56), ByShape.mark39, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 57), ByShape.mark39, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), ByShape.mark39, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 59), ByShape.mark39, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 60), ByShape.mark39, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), ByShape.mark39, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), ByShape.mark39, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 39), (blockIndex 63), ByShape.mark39, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 64), ByShape.mark39, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), ByShape.mark39, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), ByShape.mark39, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), ByShape.mark39, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), ByShape.mark39, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), ByShape.mark39, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8896
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8928


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 70), ByShape.mark39, ByShape.mark70, ByShape.template48, [
      (EN.Certificate.SharedKeys.v20438,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
      (EN.Certificate.SharedKeys.v29272,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), ByShape.mark39, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), ByShape.mark39, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), ByShape.mark39, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 74), ByShape.mark39, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), ByShape.mark39, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), ByShape.mark39, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), ByShape.mark39, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 78), ByShape.mark39, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 39), (blockIndex 79), ByShape.mark39, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 80), ByShape.mark39, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 81), ByShape.mark39, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 82), ByShape.mark39, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 83), ByShape.mark39, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 84), ByShape.mark39, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 85), ByShape.mark39, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 86), ByShape.mark39, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 87), ByShape.mark39, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 88), ByShape.mark39, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 39), (blockIndex 89), ByShape.mark39, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 90), ByShape.mark39, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 91), ByShape.mark39, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 92), ByShape.mark39, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 93), ByShape.mark39, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 94), ByShape.mark39, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 95), ByShape.mark39, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 96), ByShape.mark39, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 97), ByShape.mark39, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 98), ByShape.mark39, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 99), ByShape.mark39, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 100), ByShape.mark39, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 101), ByShape.mark39, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8928
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8960


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 102), ByShape.mark39, ByShape.mark102, ByShape.template51, [
      (EN.Certificate.SharedKeys.v20077,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
      (EN.Certificate.SharedKeys.v29773,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 103), ByShape.mark39, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 39), (blockIndex 104), ByShape.mark39, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 105), ByShape.mark39, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 106), ByShape.mark39, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 107), ByShape.mark39, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 108), ByShape.mark39, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 109), ByShape.mark39, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 110), ByShape.mark39, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 111), ByShape.mark39, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 112), ByShape.mark39, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 39), (blockIndex 113), ByShape.mark39, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 114), ByShape.mark39, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 115), ByShape.mark39, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 116), ByShape.mark39, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 117), ByShape.mark39, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 118), ByShape.mark39, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 119), ByShape.mark39, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20521,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 120), ByShape.mark39, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 121), ByShape.mark39, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 39), (blockIndex 122), ByShape.mark39, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 123), ByShape.mark39, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 124), ByShape.mark39, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 125), ByShape.mark39, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 126), ByShape.mark39, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 127), ByShape.mark39, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 128), ByShape.mark39, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 129), ByShape.mark39, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 130), ByShape.mark39, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 131), ByShape.mark39, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 39), (blockIndex 132), ByShape.mark39, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 133), ByShape.mark39, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8960
end
end
end
