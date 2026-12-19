/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block281.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block192.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block183.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block283Matrix

/-! Check gluing witnesses and assemble the verified table for block 292. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock292.B0000 -/
section
/- ENReplay.Batches.GluingBlock292.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07078 v08650;v07024 v08563;v07057 v08636;v07084 v08589;v09496 v09581;v09504 v09593;v09501 v09\
    586;v09504 v09553;v09785 v09960;v09774 v10016;v09754 v09883;v09796 v10023;v09774 v09925;v0547\
    1 v06375;v05428 v06277;v05454 v06312;v05428 v06235;v08325 v08880;v08267 v08754;v08308 v08859;v\
    08291 v08796;v08267 v08705;v09567 v09699;v09560 v09725;v09586 v09739;v09593 v09685;v09527 v096\
    59;v09939 v10171;v10002 v10197;v09897 v10131;v10023 v10211;v09974 v10157;v09848 v10105"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07078/103245/103245 v08650/435012/345102;v07024/103245/103245 v08563/435012/345102;v07057/103\
    254/103254 v08636/435021/354102;v07084/103245/103245 v08589/435012/345102;v09496/021345/02134\
    5 v09581/543201/453210;v09504/102453/102534 v09593/543201/453210;v09501/021345/021345 v09586/5\
    43201/453210;v09504/021345/021345 v09553/534210/543120;v09785/435120/534102 v09960/534210/5431\
    20;v09774/102453/102534 v10016/534210/543120;v09754/534210/543120 v09883/534210/543120;v09796/\
    435120/534102 v10023/534210/543120;v09774/534210/543120 v09925/534210/543120;v05471/135024/304\
    152 v06375/345012/345012;v05428/135024/304152 v06277/345012/345012;v05454/245013/340512 v06312\
    /345012/345012;v05428/245013/340512 v06235/345012/345012;v08325/435021/354102 v08880/435021/35\
    4102;v08267/215043/310542 v08754/435021/354102;v08308/215043/310542 v08859/435021/354102;v0829\
    1/215043/310542 v08796/435021/354102;v08267/435021/354102 v08705/435021/354102;v09567/435120/5\
    34102 v09699/435120/534102;v09560/345021/354012 v09725/435120/534102;v09586/345021/354012 v097\
    39/435120/534102;v09593/435120/534102 v09685/534210/543120;v09527/345021/354012 v09659/435120/\
    534102;v09939/435120/534102 v10171/435120/534102;v10002/435120/534102 v10197/435120/534102;v09\
    897/435120/534102 v10131/534210/543120;v10023/435120/534102 v10211/435120/534102;v09974/435120\
    /534102 v10157/534210/543120;v09848/435120/534102 v10105/435120/534102"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((33 + 15) / 16)) j) := by
  decide +kernel

theorem Row000From000Tail : ∀ j : Fin 33, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 33, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 33) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v07011 v08538;v07017 v08556;v07031 v08544;v09501 v09586;v09492 v09600;v09496 v09607;v09504 v0\
    9560;v09770 v09967;v09758 v10030;v09747 v09890;v09785 v10037;v09781 v09932;v05435 v06291;v0540\
    9 v06256;v05421 v06263;v05416 v06214;v08260 v08740;v08227 v08712;v08246 v08733;v08239 v08719;v\
    08234 v08663;v09548 v09678;v09534 v09706;v09541 v09713;v09553 v09692;v09513 v09638;v09918 v101\
    50;v09981 v10178;v09876 v10124;v09988 v10185;v09953 v10164;v09827 v10084"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07011/103245/103245 v08538/435012/345102;v07017/103254/103254 v08556/435021/354102;v07031/10\
    3245/103245 v08544/435012/345102;v09501/012354/012354 v09586/534210/543120;v09492/102453/10253\
    4 v09600/534210/543120;v09496/354012/345021 v09607/543201/453210;v09504/210534/210453 v09560/5\
    34210/543120;v09770/435120/534102 v09967/534210/543120;v09758/102453/102534 v10030/534210/5431\
    20;v09747/102453/102534 v09890/534210/543120;v09785/102453/102534 v10037/534210/543120;v09781/\
    534210/543120 v09932/534210/543120;v05435/135024/304152 v06291/345012/345012;v05409/135024/304\
    152 v06256/345012/345012;v05421/135024/304152 v06263/345012/345012;v05416/245013/340512 v06214\
    /345012/345012;v08260/215043/310542 v08740/435021/354102;v08227/215043/310542 v08712/435021/35\
    4102;v08246/215043/310542 v08733/435021/354102;v08239/215043/310542 v08719/435021/354102;v0823\
    4/215043/310542 v08663/435021/354102;v09548/345021/354012 v09678/435120/534102;v09534/345021/3\
    54012 v09706/435120/534102;v09541/345021/354012 v09713/435120/534102;v09553/345021/354012 v096\
    92/534210/543120;v09513/345021/354012 v09638/435120/534102;v09918/435120/534102 v10150/435120/\
    534102;v09981/435120/534102 v10178/435120/534102;v09876/435120/534102 v10124/435120/534102;v09\
    988/435120/534102 v10185/435120/534102;v09953/435120/534102 v10164/534210/543120;v09827/435120\
    /534102 v10084/435120/534102"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 33) 1 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 33) 1 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  decide +kernel

theorem Row001From000Tail : ∀ j : Fin 32, Row001From000Claim (indexAfter (n := 33) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1

theorem Row001From000Check : ∀ j : Fin 33, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 33) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07044 v08630;v07064 v08582;v09504 v09553;v09496 v09567;v09504 v09560;v09501 v09548;v09781 v\
    09953;v09765 v09995;v09747 v09876;v09774 v10002;v09770 v09918;v05485 v06389;v05442 v06284;v054\
    59 v06319;v05435 v06242;v08320 v08873;v08253 v08747;v08301 v08852;v08284 v08789;v08260 v08698;\
    v09560 v09692;v09567 v09720;v09593 v09725;v09586 v09678;v09527 v09652;v09932 v10164;v09995 v10\
    192;v09890 v10124;v10016 v10197;v09967 v10150;v09841 v10098"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07044/103245/103245 v08630/435012/345102;v07064/103245/103245 v08582/435012/345102;v09504/0\
    12354/012354 v09553/543201/453210;v09496/102453/102534 v09567/543201/453210;v09504/201543/1205\
    43 v09560/543201/453210;v09501/201543/120543 v09548/543201/453210;v09781/435120/534102 v09953/\
    534210/543120;v09765/102453/102534 v09995/534210/543120;v09747/201543/120543 v09876/534210/543\
    120;v09774/201543/120543 v10002/534210/543120;v09770/534210/543120 v09918/534210/543120;v05485\
    /245013/340512 v06389/345012/345012;v05442/135024/304152 v06284/345012/345012;v05459/245013/34\
    0512 v06319/345012/345012;v05435/245013/340512 v06242/345012/345012;v08320/215043/310542 v0887\
    3/435021/354102;v08253/215043/310542 v08747/435021/354102;v08301/215043/310542 v08852/435021/3\
    54102;v08284/215043/310542 v08789/435021/354102;v08260/435021/354102 v08698/435021/354102;v095\
    60/435120/534102 v09692/435120/534102;v09567/345021/354012 v09720/435120/534102;v09593/345021/\
    354012 v09725/534210/543120;v09586/435120/534102 v09678/534210/543120;v09527/435120/534102 v09\
    652/435120/534102;v09932/435120/534102 v10164/435120/534102;v09995/435120/534102 v10192/435120\
    /534102;v09890/435120/534102 v10124/534210/543120;v10016/435120/534102 v10197/534210/543120;v0\
    9967/435120/534102 v10150/534210/543120;v09841/435120/534102 v10098/435120/534102"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 33) 2 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 33) 2 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  decide +kernel

theorem Row002From000Tail : ∀ j : Fin 31, Row002From000Claim (indexAfter (n := 33) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 33, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 33) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v07091 v08570;v09504 v09593;v09496 v09607;v09492 v09600;v09496 v09567;v09774 v09974;v0\
      9785 v10037;v09754 v09897;v09792 v10044;v09785 v09939;v05459 v06326;v05421 v06263;v0544\
      9 v06298;v05421 v06221;v08284 v08782;v08239 v08719;v08279 v08775;v08274 v08761;v08239 v0\
      8670;v09553 v09685;v09541 v09713;v09574 v09732;v09581 v09699;v09520 v09645;v09925 v10157\
      \x3bv09988 v10185;v09883 v10131;v10009 v10204;v09960 v10171;v09834 v10091"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07091/103245/103245 v08570/435012/345102;v09504/120435/201435 v09593/534210/543120;v09496/\
    354012/345021 v09607/543201/453210;v09492/120435/201435 v09600/543201/453210;v09496/120435/201\
    435 v09567/534210/543120;v09774/435120/534102 v09974/534210/543120;v09785/102453/102534 v10037\
    /534210/543120;v09754/435120/534102 v09897/534210/543120;v09792/435120/534102 v10044/534210/54\
    3120;v09785/534210/543120 v09939/534210/543120;v05459/135024/304152 v06326/345012/345012;v0542\
    1/135024/304152 v06263/345012/345012;v05449/245013/340512 v06298/345012/345012;v05421/245013/3\
    40512 v06221/345012/345012;v08284/435021/354102 v08782/435021/354102;v08239/215043/310542 v087\
    19/435021/354102;v08279/215043/310542 v08775/435021/354102;v08274/215043/310542 v08761/435021/\
    354102;v08239/435021/354102 v08670/435021/354102;v09553/435120/534102 v09685/435120/534102;v09\
    541/345021/354012 v09713/435120/534102;v09574/345021/354012 v09732/435120/534102;v09581/345021\
    /354012 v09699/534210/543120;v09520/345021/354012 v09645/435120/534102;v09925/435120/534102 v1\
    0157/435120/534102;v09988/435120/534102 v10185/435120/534102;v09883/435120/534102 v10131/43512\
    0/534102;v10009/435120/534102 v10204/435120/534102;v09960/435120/534102 v10171/534210/543120;v\
    09834/435120/534102 v10091/435120/534102"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 33) 3 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 33) 3 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  decide +kernel

theorem Row003From000Tail : ∀ j : Fin 30, Row003From000Claim (indexAfter (n := 33) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 33, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 33) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07078 v08650;v07084 v08589;v07024 v08563;v07057 v08636;v09785 v09960;v09796 v10023;v0977\
    4 v09925;v09774 v10016;v09754 v09883;v05471 v06375;v05454 v06312;v05428 v06277;v05428 v06235;v\
    09567 v09699;v09586 v09739;v09593 v09685;v09560 v09725;v09527 v09659;v08325 v08880;v08291 v087\
    96;v08267 v08754;v08308 v08859;v08267 v08705;v09939 v10171;v10023 v10211;v09974 v10157;v10002 \
    v10197;v09897 v10131;v09848 v10105"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07078/130245/203145 v08650/453012/345201;v07084/130245/203145 v08589/453012/345201;v07024\
    /130245/203145 v08563/453012/345201;v07057/130254/203154 v08636/453021/354201;v09785/453120/53\
    4201 v09960/543210/543210;v09796/453120/534201 v10023/543210/543210;v09774/543210/543210 v0992\
    5/543210/543210;v09774/120453/201534 v10016/543210/543210;v09754/543210/543210 v09883/543210/5\
    43210;v05471/153024/304251 v06375/354012/345021;v05454/254013/340521 v06312/354012/345021;v054\
    28/153024/304251 v06277/354012/345021;v05428/254013/340521 v06235/354012/345021;v09567/453120/\
    534201 v09699/453120/534201;v09586/354021/354021 v09739/453120/534201;v09593/453120/534201 v09\
    685/543210/543210;v09560/354021/354021 v09725/453120/534201;v09527/354021/354021 v09659/453120\
    /534201;v08325/453021/354201 v08880/453021/354201;v08291/251043/320541 v08796/453021/354201;v0\
    8267/251043/320541 v08754/453021/354201;v08308/251043/320541 v08859/453021/354201;v08267/45302\
    1/354201 v08705/453021/354201;v09939/453120/534201 v10171/453120/534201;v10023/453120/534201 v\
    10211/453120/534201;v09974/453120/534201 v10157/543210/543210;v10002/453120/534201 v10197/4531\
    20/534201;v09897/453120/534201 v10131/543210/543210;v09848/453120/534201 v10105/453120/534201"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 33) 4 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 33) 4 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  decide +kernel

theorem Row004From000Tail : ∀ j : Fin 29, Row004From000Claim (indexAfter (n := 33) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 33, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 33) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v07091 v08570;v07031 v08544;v07064 v08582;v09774 v09974;v09792 v10044;v09785 v09939;v0978\
    5 v10037;v09754 v09897;v05459 v06326;v05449 v06298;v05421 v06263;v05421 v06221;v09553 v09685;v\
    09574 v09732;v09581 v09699;v09541 v09713;v09520 v09645;v08284 v08782;v08274 v08761;v08239 v087\
    19;v08279 v08775;v08239 v08670;v09925 v10157;v10009 v10204;v09960 v10171;v09988 v10185;v09883 \
    v10131;v09834 v10091"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07091/130245/203145 v08570/453012/345201;v07031/130245/203145 v08544/453012/345201;v0706\
    4/130254/203154 v08582/453021/354201;v09774/453120/534201 v09974/543210/543210;v09792/453120/5\
    34201 v10044/543210/543210;v09785/543210/543210 v09939/543210/543210;v09785/120453/201534 v100\
    37/543210/543210;v09754/453120/534201 v09897/543210/543210;v05459/153024/304251 v06326/354012/\
    345021;v05449/254013/340521 v06298/354012/345021;v05421/153024/304251 v06263/354012/345021;v05\
    421/254013/340521 v06221/354012/345021;v09553/453120/534201 v09685/453120/534201;v09574/354021\
    /354021 v09732/453120/534201;v09581/354021/354021 v09699/543210/543210;v09541/354021/354021 v0\
    9713/453120/534201;v09520/354021/354021 v09645/453120/534201;v08284/453021/354201 v08782/45302\
    1/354201;v08274/251043/320541 v08761/453021/354201;v08239/251043/320541 v08719/453021/354201;v\
    08279/251043/320541 v08775/453021/354201;v08239/453021/354201 v08670/453021/354201;v09925/4531\
    20/534201 v10157/453120/534201;v10009/453120/534201 v10204/453120/534201;v09960/453120/534201 \
    v10171/543210/543210;v09988/453120/534201 v10185/453120/534201;v09883/453120/534201 v10131/453\
    120/534201;v09834/453120/534201 v10091/453120/534201"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 33) 5 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 33) 5 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  decide +kernel

theorem Row005From000Tail : ∀ j : Fin 28, Row005From000Claim (indexAfter (n := 33) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 33, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 33) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07011 v08538;v07017 v08556;v09770 v09967;v09785 v10037;v09781 v09932;v09758 v10030;v097\
    47 v09890;v05435 v06291;v05421 v06263;v05409 v06256;v05416 v06214;v09548 v09678;v09541 v09713;\
    v09553 v09692;v09534 v09706;v09513 v09638;v08260 v08740;v08239 v08719;v08227 v08712;v08246 v08\
    733;v08234 v08663;v09918 v10150;v09988 v10185;v09953 v10164;v09981 v10178;v09876 v10124;v0982\
    7 v10084"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07011/130245/203145 v08538/453012/345201;v07017/130254/203154 v08556/453021/354201;v097\
    70/453120/534201 v09967/543210/543210;v09785/120453/201534 v10037/543210/543210;v09781/543210/\
    543210 v09932/543210/543210;v09758/120453/201534 v10030/543210/543210;v09747/120453/201534 v09\
    890/543210/543210;v05435/153024/304251 v06291/354012/345021;v05421/153024/304251 v06263/354012\
    /345021;v05409/153024/304251 v06256/354012/345021;v05416/254013/340521 v06214/354012/345021;v0\
    9548/354021/354021 v09678/453120/534201;v09541/354021/354021 v09713/453120/534201;v09553/35402\
    1/354021 v09692/543210/543210;v09534/354021/354021 v09706/453120/534201;v09513/354021/354021 v\
    09638/453120/534201;v08260/251043/320541 v08740/453021/354201;v08239/251043/320541 v08719/4530\
    21/354201;v08227/251043/320541 v08712/453021/354201;v08246/251043/320541 v08733/453021/354201;\
    v08234/251043/320541 v08663/453021/354201;v09918/453120/534201 v10150/453120/534201;v09988/453\
    120/534201 v10185/453120/534201;v09953/453120/534201 v10164/543210/543210;v09981/453120/53420\
    1 v10178/453120/534201;v09876/453120/534201 v10124/453120/534201;v09827/453120/534201 v10084/4\
    53120/534201"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 33) 6 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 33) 6 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  decide +kernel

theorem Row006From000Tail : ∀ j : Fin 27, Row006From000Claim (indexAfter (n := 33) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 33, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 33) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v07044 v08630;v09781 v09953;v09774 v10002;v09770 v09918;v09765 v09995;v09747 v0987\
      6;v05485 v06389;v05459 v06319;v05442 v06284;v05435 v06242;v09560 v09692;v09593 v09725;v0\
      9586 v09678;v09567 v09720;v09527 v09652;v08320 v08873;v08284 v08789;v08253 v08747;v0830\
      1 v08852;v08260 v08698;v09932 v10164;v10016 v10197;v09967 v10150;v09995 v10192;v09890 v1\
      0124;v09841 v10098"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07044/130245/203145 v08630/453012/345201;v09781/453120/534201 v09953/543210/54321\
      0;v09774/210543/210543 v10002/543210/543210;v09770/543210/543210 v09918/543210/543210;v0\
      9765/120453/201534 v09995/543210/543210;v09747/210543/210543 v09876/543210/543210;v05485\
      /254013/340521 v06389/354012/345021;v05459/254013/340521 v06319/354012/345021;v05442/153\
      024/304251 v06284/354012/345021;v05435/254013/340521 v06242/354012/345021;v09560/453120/\
      534201 v09692/453120/534201;v09593/354021/354021 v09725/543210/543210;v09586/453120/5342\
      01 v09678/543210/543210;v09567/354021/354021 v09720/453120/534201;v09527/453120/534201 v\
      09652/453120/534201;v08320/251043/320541 v08873/453021/354201;v08284/251043/320541 v0878\
      9/453021/354201;v08253/251043/320541 v08747/453021/354201;v08301/251043/320541 v08852/45\
      3021/354201;v08260/453021/354201 v08698/453021/354201;v09932/453120/534201 v10164/453120\
      /534201;v10016/453120/534201 v10197/543210/543210;v09967/453120/534201 v10150/543210/543\
      210;v09995/453120/534201 v10192/453120/534201;v09890/453120/534201 v10124/543210/543210;\
      v09841/453120/534201 v10098/453120/534201"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 33) 7 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 33) 7 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  decide +kernel

theorem Row007From000Tail : ∀ j : Fin 26, Row007From000Claim (indexAfter (n := 33) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 33, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 33) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v10962 v11053;v10967 v11058;v10949 v11026;v10967 v11058;v10949 v11026;v07588 v07775;v0\
    7581 v07768;v07581 v07768;v07577 v07762;v10347 v10600;v10326 v10607;v10340 v10593;v10333 v1061\
    4;v10319 v10586;v10347 v10600;v10333 v10614;v10326 v10607;v10340 v10593;v10319 v10586;v11183 v\
    11408;v11236 v11461;v11149 v11374;v11236 v11461;v11149 v11374;v11102 v11327"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v10962/534201/453120 v11053/534201/453120;v10967/201534/120453 v11058/534201/453120;v1\
    0949/534210/543120 v11026/534210/543120;v10967/210534/210453 v11058/543201/453210;v10949/54321\
    0/543210 v11026/543210/543210;v07588/345102/435012 v07775/345102/435012;v07581/345102/435012 v\
    07768/345102/435012;v07581/354102/435021 v07768/354102/435021;v07577/345102/435012 v07762/3451\
    02/435012;v10347/435102/435102 v10600/534201/453120;v10326/435102/435102 v10607/534201/453120;\
    v10340/435102/435102 v10593/534201/453120;v10333/435102/435102 v10614/534201/453120;v10319/435\
    102/435102 v10586/534201/453120;v10347/453102/435201 v10600/543201/453210;v10333/453102/43520\
    1 v10614/543201/453210;v10326/453102/435201 v10607/543201/453210;v10340/453102/435201 v10593/5\
    43201/453210;v10319/453102/435201 v10586/543201/453210;v11183/534210/543120 v11408/534210/5431\
    20;v11236/534210/543120 v11461/534210/543120;v11149/534210/543120 v11374/534210/543120;v11236/\
    543210/543210 v11461/543210/543210;v11149/543210/543210 v11374/543210/543210;v11102/534210/543\
    120 v11327/534210/543120"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 33) 8 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 33) 8 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  decide +kernel

theorem Row008From000Tail : ∀ j : Fin 25, Row008From000Claim (indexAfter (n := 33) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 33, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 33) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10949 v11040;v07616 v07854;v07594 v07841;v\
    07601 v07848;v07570 v07828;v10392 v10691;v10373 v10705;v10387 v10670;v10380 v10712;v10359 v106\
    42;v10406 v10698;v10399 v10719;v10380 v10712;v10392 v10677;v10366 v10649;v11189 v11414;v11243 \
    v11468;v11156 v11381;v11250 v11475;v11163 v11388;v11108 v11333"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v10956/201534/120453 v11065/534201/453120;v10939/201543/120543 v11033/534210/543\
      120;v10962/201534/120453 v11071/534201/453120;v10949/210543/210543 v11040/543210/543210;\
      v07616/245013/340512 v07854/345102/435012;v07594/245013/340512 v07841/345102/435012;v076\
      01/245013/340512 v07848/345102/435012;v07570/245013/340512 v07828/345102/435012;v10392/4\
      35102/435102 v10691/534201/453120;v10373/435102/435102 v10705/534201/453120;v10387/43510\
      2/435102 v10670/534201/453120;v10380/435102/435102 v10712/534201/453120;v10359/435102/43\
      5102 v10642/534201/453120;v10406/453102/435201 v10698/543201/453210;v10399/453102/43520\
      1 v10719/543201/453210;v10380/453102/435201 v10712/543201/453210;v10392/543201/453210 v1\
      0677/543201/453210;v10366/453102/435201 v10649/543201/453210;v11189/534210/543120 v11414\
      /534210/543120;v11243/534210/543120 v11468/534210/543120;v11156/534210/543120 v11381/534\
      210/543120;v11250/534210/543120 v11475/534210/543120;v11163/543210/543210 v11388/543210/\
      543210;v11108/534210/543120 v11333/534210/543120"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 33) 9 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 33) 9 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  decide +kernel

theorem Row009From000Tail : ∀ j : Fin 24, Row009From000Claim (indexAfter (n := 33) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 33, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 33) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v10933 v11015;v10949 v11040;v10946 v11021;v07616 v07815;v07607 v07801;v07612 v07808;\
    v07581 v07794;v10300 v10509;v10293 v10516;v10293 v10502;v10300 v10523;v10288 v10495;v10333 v10\
    558;v10347 v10572;v10340 v10565;v10326 v10551;v10319 v10544;v11176 v11401;v11216 v11441;v1113\
    5 v11360;v11223 v11448;v11142 v11367;v11095 v11320"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v10933/201534/120453 v11015/534201/453120;v10949/201534/120453 v11040/534201/453120;\
    v10946/201534/120453 v11021/534201/453120;v07616/345102/435012 v07815/345102/435012;v07607/345\
    102/435012 v07801/345102/435012;v07612/345102/435012 v07808/345102/435012;v07581/245013/34051\
    2 v07794/345102/435012;v10300/534201/453120 v10509/534201/453120;v10293/435102/435102 v10516/5\
    34201/453120;v10293/534201/453120 v10502/534201/453120;v10300/435102/435102 v10523/534201/4531\
    20;v10288/435102/435102 v10495/534201/453120;v10333/543201/453210 v10558/543201/453210;v10347/\
    543201/453210 v10572/543201/453210;v10340/543201/453210 v10565/543201/453210;v10326/543201/453\
    210 v10551/543201/453210;v10319/543201/453210 v10544/543201/453210;v11176/534210/543120 v11401\
    /534210/543120;v11216/534210/543120 v11441/534210/543120;v11135/534210/543120 v11360/534210/54\
    3120;v11223/534210/543120 v11448/534210/543120;v11142/543210/543210 v11367/543210/543210;v1109\
    5/534210/543120 v11320/534210/543120"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 33) 10 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 33) 10 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  decide +kernel

theorem Row010From000Tail : ∀ j : Fin 23, Row010From000Claim (indexAfter (n := 33) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 33, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 33) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v10956 v11065;v10939 v11033;v07616 v07854;v07601 v07848;v07594 v07841;v07570 v\
      07828;v10406 v10698;v10380 v10712;v10392 v10677;v10399 v10719;v10366 v10649;v10392 v1069\
      1;v10380 v10712;v10373 v10705;v10387 v10670;v10359 v10642;v11189 v11414;v11250 v11475;v1\
      1163 v11388;v11243 v11468;v11156 v11381;v11108 v11333"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v10956/210534/210453 v11065/543201/453210;v10939/210543/210543 v11033/543210/5\
      43210;v07616/254013/340521 v07854/354102/435021;v07601/245013/340512 v07848/345102/43501\
      2;v07594/254013/340521 v07841/354102/435021;v07570/254013/340521 v07828/354102/435021;v1\
      0406/435102/435102 v10698/534201/453120;v10380/435102/435102 v10712/534201/453120;v10392\
      /534201/453120 v10677/534201/453120;v10399/435102/435102 v10719/534201/453120;v10366/435\
      102/435102 v10649/534201/453120;v10392/453102/435201 v10691/543201/453210;v10380/453102/\
      435201 v10712/543201/453210;v10373/453102/435201 v10705/543201/453210;v10387/453102/4352\
      01 v10670/543201/453210;v10359/453102/435201 v10642/543201/453210;v11189/543210/543210 v\
      11414/543210/543210;v11250/534210/543120 v11475/534210/543120;v11163/534210/543120 v1138\
      8/534210/543120;v11243/543210/543210 v11468/543210/543210;v11156/543210/543210 v11381/54\
      3210/543210;v11108/543210/543210 v11333/543210/543210"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 33) 11 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 33) 11 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  decide +kernel

theorem Row011From000Tail : ∀ j : Fin 22, Row011From000Claim (indexAfter (n := 33) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 33, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 33) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock292.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v10933 v11015;v07616 v07815;v07612 v07808;v07607 v07801;v07581 v07794;v10333 v1055\
    8;v10340 v10565;v10326 v10551;v10347 v10572;v10319 v10544;v10300 v10509;v10300 v10523;v10293 v\
    10516;v10293 v10502;v10288 v10495;v11176 v11401;v11223 v11448;v11142 v11367;v11216 v11441;v111\
    35 v11360;v11095 v11320"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v10933/210534/210453 v11015/543201/453210;v07616/354102/435021 v07815/354102/43502\
    1;v07612/354102/435021 v07808/354102/435021;v07607/354102/435021 v07801/354102/435021;v07581/2\
    54013/340521 v07794/354102/435021;v10333/534201/453120 v10558/534201/453120;v10340/534201/4531\
    20 v10565/534201/453120;v10326/534201/453120 v10551/534201/453120;v10347/534201/453120 v10572/\
    534201/453120;v10319/534201/453120 v10544/534201/453120;v10300/543201/453210 v10509/543201/453\
    210;v10300/453102/435201 v10523/543201/453210;v10293/453102/435201 v10516/543201/453210;v10293\
    /543201/453210 v10502/543201/453210;v10288/453102/435201 v10495/543201/453210;v11176/543210/54\
    3210 v11401/543210/543210;v11223/543210/543210 v11448/543210/543210;v11142/534210/543120 v1136\
    7/534210/543120;v11216/543210/543210 v11441/543210/543210;v11135/543210/543210 v11360/543210/5\
    43210;v11095/543210/543210 v11320/543210/543210"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 33) 12 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 33) 12 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  decide +kernel

theorem Row012From000Tail : ∀ j : Fin 21, Row012From000Claim (indexAfter (n := 33) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 33, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 33) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v04122 v04637;v04109 v04613;v04109 v04613;v04092 v04590;v05658 v06627;v05609 v065\
    43;v05672 v06641;v05637 v06578;v05532 v06452;v05658 v06627;v05637 v06578;v05609 v06543;v05672 \
    v06641;v05532 v06452;v07672 v07975;v07700 v08054;v07700 v08015;v07700 v08054;v07700 v08015;v07\
    644 v07905"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v04122/145023/304512 v04637/345012/345012;v04109/145023/304512 v04613/345012/3450\
    12;v04109/154023/304521 v04613/354012/345021;v04092/145032/305412 v04590/345021/354012;v05658/\
    245031/350412 v06627/345021/354012;v05609/245031/350412 v06543/345021/354012;v05672/245031/350\
    412 v06641/345021/354012;v05637/245031/350412 v06578/345021/354012;v05532/245031/350412 v06452\
    /345021/354012;v05658/254031/350421 v06627/354021/354021;v05637/254031/350421 v06578/354021/35\
    4021;v05609/254031/350421 v06543/354021/354021;v05672/254031/350421 v06641/354021/354021;v0553\
    2/254031/350421 v06452/354021/354021;v07672/345120/534012 v07975/345120/534012;v07700/245031/3\
    50412 v08054/345120/534012;v07700/345120/534012 v08015/345120/534012;v07700/254031/350421 v080\
    54/354120/534021;v07700/354120/534021 v08015/354120/534021;v07644/245031/350412 v07905/345120/\
    534012"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 33) 13 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 33) 13 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  decide +kernel

theorem Row013From000Tail : ∀ j : Fin 20, Row013From000Claim (indexAfter (n := 33) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 33, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 33) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v04098 v04596;v04104 v04602;v04079 v04571;v05595 v06529;v05581 v06508;v05602 v06\
    536;v05588 v06515;v05504 v06417;v05623 v06564;v05616 v06550;v05588 v06515;v05630 v06571;v0551\
    1 v06424;v07665 v07968;v07678 v08041;v07691 v08001;v07685 v08048;v07696 v08008;v07637 v07898"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v04098/145023/304512 v04596/345012/345012;v04104/145023/304512 v04602/345012/345\
    012;v04079/145032/305412 v04571/345021/354012;v05595/245031/350412 v06529/345021/354012;v05581\
    /245031/350412 v06508/345021/354012;v05602/245031/350412 v06536/345021/354012;v05588/245031/35\
    0412 v06515/345021/354012;v05504/245031/350412 v06417/345021/354012;v05623/254031/350421 v0656\
    4/354021/354021;v05616/254031/350421 v06550/354021/354021;v05588/254031/350421 v06515/354021/3\
    54021;v05630/254031/350421 v06571/354021/354021;v05511/254031/350421 v06424/354021/354021;v076\
    65/345120/534012 v07968/345120/534012;v07678/245031/350412 v08041/345120/534012;v07691/245031/\
    350412 v08001/345120/534012;v07685/245031/350412 v08048/345120/534012;v07696/245031/350412 v08\
    008/354120/534021;v07637/245031/350412 v07898/345120/534012"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 33) 14 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 33) 14 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  decide +kernel

theorem Row014From000Tail : ∀ j : Fin 19, Row014From000Claim (indexAfter (n := 33) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 33, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 33) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v04098 v04596;v04079 v04571;v05623 v06564;v05588 v06515;v05630 v06571;v05616 v0\
    6550;v05511 v06424;v05595 v06529;v05588 v06515;v05581 v06508;v05602 v06536;v05504 v06417;v0766\
    5 v07968;v07685 v08048;v07696 v08008;v07678 v08041;v07691 v08001;v07637 v07898"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v04098/154023/304521 v04596/354012/345021;v04079/154032/305421 v04571/354021/35\
    4021;v05623/245031/350412 v06564/345021/354012;v05588/245031/350412 v06515/345021/354012;v0563\
    0/245031/350412 v06571/345021/354012;v05616/245031/350412 v06550/345021/354012;v05511/245031/3\
    50412 v06424/345021/354012;v05595/254031/350421 v06529/354021/354021;v05588/254031/350421 v065\
    15/354021/354021;v05581/254031/350421 v06508/354021/354021;v05602/254031/350421 v06536/354021/\
    354021;v05504/254031/350421 v06417/354021/354021;v07665/354120/534021 v07968/354120/534021;v07\
    685/245031/350412 v08048/345120/534012;v07696/254031/350421 v08008/345120/534012;v07678/254031\
    /350421 v08041/354120/534021;v07691/254031/350421 v08001/354120/534021;v07637/254031/350421 v0\
    7898/354120/534021"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 33) 15 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 33) 15 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  decide +kernel

theorem Row015From000Tail : ∀ j : Fin 18, Row015From000Claim (indexAfter (n := 33) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 33, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 33) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v04074 v04566;v05560 v06487;v05546 v06466;v05567 v06494;v05553 v06473;v05497 v\
    06410;v05560 v06487;v05553 v06473;v05546 v06466;v05567 v06494;v05497 v06410;v07661 v07962;v076\
    54 v08028;v07665 v07994;v07654 v08028;v07665 v07994;v07631 v07892"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v04074/145023/304512 v04566/345012/345012;v05560/245031/350412 v06487/345021/3\
    54012;v05546/245031/350412 v06466/345021/354012;v05567/245031/350412 v06494/345021/354012;v055\
    53/245031/350412 v06473/345021/354012;v05497/245031/350412 v06410/345021/354012;v05560/254031/\
    350421 v06487/354021/354021;v05553/254031/350421 v06473/354021/354021;v05546/254031/350421 v06\
    466/354021/354021;v05567/254031/350421 v06494/354021/354021;v05497/254031/350421 v06410/354021\
    /354021;v07661/245031/350412 v07962/345120/534012;v07654/245031/350412 v08028/345120/534012;v0\
    7665/245031/350412 v07994/345120/534012;v07654/254031/350421 v08028/354120/534021;v07665/25403\
    1/350421 v07994/354120/534021;v07631/245031/350412 v07892/345120/534012"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 33) 16 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 33) 16 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  decide +kernel

theorem Row016From000Tail : ∀ j : Fin 17, Row016From000Claim (indexAfter (n := 33) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 33, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 33) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v08472 v09082;v08411 v08995;v08458 v09068;v08431 v09021;v08385 v08963;v09720 \
    v10271;v09692 v10264;v09678 v10259;v09725 v10264;v09652 v10240;v10572 v10865;v10677 v10910;v10\
    523 v10818;v10698 v10924;v10614 v10851;v10467 v10787"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08472/435012/345102 v09082/435012/345102;v08411/435012/345102 v08995/435012/\
    345102;v08458/435021/354102 v09068/435021/354102;v08431/435012/345102 v09021/435012/345102;v08\
    385/435021/354102 v08963/435021/354102;v09720/354012/345021 v10271/453102/435201;v09692/345021\
    /354012 v10264/453102/435201;v09678/354012/345021 v10259/354012/345021;v09725/354012/345021 v1\
    0264/534210/543120;v09652/345021/354012 v10240/345021/354012;v10572/435120/534102 v10865/43512\
    0/534102;v10677/435120/534102 v10910/435120/534102;v10523/435120/534102 v10818/534210/543120;v\
    10698/435120/534102 v10924/435120/534102;v10614/435120/534102 v10851/534210/543120;v10467/4351\
    20/534102 v10787/435120/534102"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Tail : ∀ j : Fin 16, Row017From000Claim (indexAfter (n := 33) 17 j) := by
  decide +kernel

theorem Row017From000Check : ∀ j : Fin 33, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 33) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08350 v08921;v09678 v10259;v0966\
    6 v10247;v09673 v10254;v09685 v10264;v09624 v10226;v10551 v10844;v10656 v10891;v10502 v10811;v\
    10663 v10898;v10593 v10858;v10446 v10766"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08392/435012/345102 v08970/435012/345102;v08404/435021/354102 v08988/435021\
    /354102;v08398/435012/345102 v08976/435012/345102;v08350/435021/354102 v08921/435021/354102;v0\
    9678/345021/354012 v10259/345021/354012;v09666/345021/354012 v10247/345021/354012;v09673/35401\
    2/345021 v10254/354012/345021;v09685/345021/354012 v10264/345021/354012;v09624/345021/354012 v\
    10226/345021/354012;v10551/435120/534102 v10844/435120/534102;v10656/435120/534102 v10891/4351\
    20/534102;v10502/435120/534102 v10811/435120/534102;v10663/435120/534102 v10898/435120/534102;\
    v10593/435120/534102 v10858/534210/543120;v10446/435120/534102 v10766/435120/534102"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Tail : ∀ j : Fin 15, Row018From000Claim (indexAfter (n := 33) 18 j) := by
  decide +kernel

theorem Row018From000Check : ∀ j : Fin 33, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 33) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v08452 v09062;v08424 v09014;v08378 v08956;v09725 v10264;v09699 v10271;v0968\
    5 v10264;v09739 v10259;v09659 v10240;v10565 v10858;v10670 v10905;v10516 v10811;v10691 v10910;v\
    10607 v10844;v10460 v10780"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08452/435012/345102 v09062/435012/345102;v08424/435012/345102 v09014/\
      435012/345102;v08378/435021/354102 v08956/435021/354102;v09725/345021/354012 v10264/5432\
      01/453210;v09699/345021/354012 v10271/345021/354012;v09685/354012/345021 v10264/354012/3\
      45021;v09739/354012/345021 v10259/534210/543120;v09659/345021/354012 v10240/435120/53410\
      2;v10565/435120/534102 v10858/435120/534102;v10670/435120/534102 v10905/435120/534102;v1\
      0516/435120/534102 v10811/534210/543120;v10691/435120/534102 v10910/534210/543120;v10607\
      /435120/534102 v10844/534210/543120;v10460/435120/534102 v10780/435120/534102"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Tail : ∀ j : Fin 14, Row019From000Claim (indexAfter (n := 33) 19 j) := by
  decide +kernel

theorem Row019From000Check : ∀ j : Fin 33, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 33) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08418 v09002;v08357 v08928;v09692 v10264;v09673 v10254;v09666 v10247;v096\
    99 v10271;v09631 v10233;v10558 v10851;v10663 v10898;v10509 v10818;v10684 v10917;v10600 v10865;\
    v10453 v10773"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08418/435012/345102 v09002/435012/345102;v08357/435021/354102 v08928/4350\
    21/354102;v09692/354012/345021 v10264/435120/534102;v09673/354012/345021 v10254/354012/345021;\
    v09666/354012/345021 v10247/354012/345021;v09699/354012/345021 v10271/354012/345021;v09631/345\
    021/354012 v10233/345021/354012;v10558/435120/534102 v10851/435120/534102;v10663/435120/53410\
    2 v10898/435120/534102;v10509/435120/534102 v10818/435120/534102;v10684/435120/534102 v10917/4\
    35120/534102;v10600/435120/534102 v10865/534210/543120;v10453/435120/534102 v10773/435120/5341\
    02"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Tail : ∀ j : Fin 13, Row020From000Claim (indexAfter (n := 33) 20 j) := by
  decide +kernel

theorem Row020From000Check : ∀ j : Fin 33, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 33) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v08344 v08915;v09652 v10240;v09631 v10233;v09624 v10226;v09659 v10240;v09\
    619 v10221;v10544 v10837;v10628 v10877;v10495 v10806;v10635 v10884;v10586 v10837;v10439 v10759"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08344/435012/345102 v08915/435012/345102;v09652/354012/345021 v1024\
      0/354012/345021;v09631/354012/345021 v10233/354012/345021;v09624/354012/345021 v10226/35\
      4012/345021;v09659/354012/345021 v10240/453102/435201;v09619/354012/345021 v10221/354012\
      /345021;v10544/435120/534102 v10837/435120/534102;v10628/435120/534102 v10877/435120/534\
      102;v10495/435120/534102 v10806/435120/534102;v10635/435120/534102 v10884/435120/534102;\
      v10586/435120/534102 v10837/534210/543120;v10439/435120/534102 v10759/435120/534102"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Tail : ∀ j : Fin 12, Row021From000Claim (indexAfter (n := 33) 21 j) := by
  decide +kernel

theorem Row021From000Check : ∀ j : Fin 33, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 33) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08431 v09021;v08411 v08995;v08458 v09068;v08385 v08963;v1\
    0572 v10865;v10698 v10924;v10614 v10851;v10677 v10910;v10523 v10818;v10467 v10787"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08472/453012/345201 v09082/453012/345201;v08431/453012/345201 v09021/45\
    3012/345201;v08411/453012/345201 v08995/453012/345201;v08458/453021/354201 v09068/453021/35420\
    1;v08385/453021/354201 v08963/453021/354201;v10572/453120/534201 v10865/453120/534201;v10698/4\
    53120/534201 v10924/453120/534201;v10614/453120/534201 v10851/543210/543210;v10677/453120/5342\
    01 v10910/453120/534201;v10523/453120/534201 v10818/543210/543210;v10467/453120/534201 v10787/\
    453120/534201"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Tail : ∀ j : Fin 11, Row022From000Claim (indexAfter (n := 33) 22 j) := by
  decide +kernel

theorem Row022From000Check : ∀ j : Fin 33, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 33) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08424 v09014;v08357 v08928;v10558 v10851;v\
    10684 v10917;v10600 v10865;v10663 v10898;v10509 v10818;v10453 v10773"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08418/453012/345201 v09002/453012/345201;v08398/453012/345201 v08976/4\
    53012/345201;v08424/453021/354201 v09014/453021/354201;v08357/453021/354201 v08928/453021/3542\
    01;v10558/453120/534201 v10851/453120/534201;v10684/453120/534201 v10917/453120/534201;v10600/\
    453120/534201 v10865/543210/543210;v10663/453120/534201 v10898/453120/534201;v10509/453120/534\
    201 v10818/453120/534201;v10453/453120/534201 v10773/453120/534201"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Tail : ∀ j : Fin 10, Row023From000Claim (indexAfter (n := 33) 23 j) := by
  decide +kernel

theorem Row023From000Check : ∀ j : Fin 33, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 33) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock292.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08350 v08921;v10551 v10844;v10663 v10898;\
    v10593 v10858;v10656 v10891;v10502 v10811;v10446 v10766"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392/453012/345201 v08970/453012/345201;v08404/453021/354201 v08988/\
    453021/354201;v08350/453021/354201 v08921/453021/354201;v10551/453120/534201 v10844/453120/534\
    201;v10663/453120/534201 v10898/453120/534201;v10593/453120/534201 v10858/543210/543210;v10656\
    /453120/534201 v10891/453120/534201;v10502/453120/534201 v10811/453120/534201;v10446/453120/53\
    4201 v10766/453120/534201"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Tail : ∀ j : Fin 9, Row024From000Claim (indexAfter (n := 33) 24 j) := by
  decide +kernel

theorem Row024From000Check : ∀ j : Fin 33, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 33) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v08378 v08956;v10565 v10858;v10691 v10910;v10607 v\
      10844;v10670 v10905;v10516 v10811;v10460 v10780"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452/453012/345201 v09062/453012/345201;v08378/453021/354201 v08956\
    /453021/354201;v10565/453120/534201 v10858/453120/534201;v10691/453120/534201 v10910/543210/54\
    3210;v10607/453120/534201 v10844/543210/543210;v10670/453120/534201 v10905/453120/534201;v1051\
    6/453120/534201 v10811/543210/543210;v10460/453120/534201 v10780/453120/534201"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Tail : ∀ j : Fin 8, Row025From000Claim (indexAfter (n := 33) 25 j) := by
  decide +kernel

theorem Row025From000Check : ∀ j : Fin 33, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 33) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v10544 v10837;v10635 v10884;v10586 v10837;v10628 v1087\
    7;v10495 v10806;v10439 v10759"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344/453012/345201 v08915/453012/345201;v10544/453120/534201 v1083\
    7/453120/534201;v10635/453120/534201 v10884/453120/534201;v10586/453120/534201 v10837/543210/5\
    43210;v10628/453120/534201 v10877/453120/534201;v10495/453120/534201 v10806/453120/534201;v104\
    39/453120/534201 v10759/453120/534201"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Tail : ∀ j : Fin 7, Row026From000Claim (indexAfter (n := 33) 26 j) := by
  decide +kernel

theorem Row026From000Check : ∀ j : Fin 33, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 33) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11588 v11743;v11556 v11711;v11588 v11743;v11556 v117\
    11;v11512 v11667"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/534201/453120 v11738/534201/453120;v11588/534201/453120 v117\
    43/534201/453120;v11556/534210/543120 v11711/534210/543120;v11588/543201/453210 v11743/543201/\
    453210;v11556/543210/543210 v11711/543210/543210;v11512/534210/543120 v11667/534210/543120"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Tail : ∀ j : Fin 6, Row027From000Claim (indexAfter (n := 33) 27 j) := by
  decide +kernel

theorem Row027From000Check : ∀ j : Fin 33, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 33) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11570 v11725;v11518 v11\
    673"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/534201/453120 v11750/534201/453120;v11563/534210/543120 v11\
    718/534210/543120;v11601/534201/453120 v11756/534201/453120;v11570/543210/543210 v11725/543210\
    /543210;v11518/534210/543120 v11673/534210/543120"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Tail : ∀ j : Fin 5, Row028From000Claim (indexAfter (n := 33) 28 j) := by
  decide +kernel

theorem Row028From000Check : ∀ j : Fin 33, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 33) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11551 v11706;v11505 v11660"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/534201/453120 v11700/534201/453120;v11570/534201/453120 v1\
    1725/534201/453120;v11551/534201/453120 v11706/534201/453120;v11505/534210/543120 v11660/53421\
    0/543120"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Tail : ∀ j : Fin 4, Row029From000Claim (indexAfter (n := 33) 29 j) := by
  decide +kernel

theorem Row029From000Check : ∀ j : Fin 33, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 33) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11518 v11673"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/543201/453210 v11750/543201/453210;v11563/543210/543210 v\
    11718/543210/543210;v11518/543210/543210 v11673/543210/543210"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Tail : ∀ j : Fin 3, Row030From000Claim (indexAfter (n := 33) 30 j) := by
  decide +kernel

theorem Row030From000Check : ∀ j : Fin 33, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 33) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11505 v11660"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/543201/453210 v11700/543201/453210;v11505/543210/543210 \
    v11660/543210/543210"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Tail : ∀ j : Fin 2, Row031From000Claim (indexAfter (n := 33) 31 j) := by
  decide +kernel

theorem Row031From000Check : ∀ j : Fin 33, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 33) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block292.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/534201/453120 v11655/534201/453120"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 33) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 33) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Tail : ∀ j : Fin 1, Row032From000Claim (indexAfter (n := 33) 32 j) := by
  decide +kernel

theorem Row032From000Check : ∀ j : Fin 33, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 33) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block292.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block292 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block292



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block292.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block292.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block292.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block292.Rows032From000.Row032From000OK j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block292.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block292.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block292.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block292.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block292
end
end
