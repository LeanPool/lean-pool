/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block192.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block198Matrix

/-! Check gluing witnesses and assemble the verified table for block 230. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock230.B0000 -/
section
/- ENReplay.Batches.GluingBlock230.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07031 v08544;v07024 v08563;v09492 v09600;v09496 v09607;v09504 v09\
    560;v09501 v09586;v09758 v10030;v09747 v09890;v09785 v10037;v09781 v09932;v09770 v09967;v0540\
    9 v06256;v05421 v06263;v05435 v06291;v05416 v06214;v08227 v08712;v08246 v08733;v08239 v08719;v\
    08260 v08740;v08234 v08663;v09534 v09706;v09541 v09713;v09553 v09692;v09548 v09678;v09513 v096\
    38;v09981 v10178;v09876 v10124;v09988 v10185;v09953 v10164;v09918 v10150;v09827 v10084"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/031245/023145 v08538/354012/345021;v07017/031254/023154 v08556/354021/354021;v07031/031\
    245/023145 v08544/354012/345021;v07024/031254/023154 v08563/354021/354021;v09492/021453/02153\
    4 v09600/345210/543012;v09496/543012/345210 v09607/435201/453102;v09504/102534/102453 v09560/3\
    45210/543012;v09501/120354/201354 v09586/345210/543012;v09758/021453/021534 v10030/345210/5430\
    12;v09747/021453/021534 v09890/345210/543012;v09785/021453/021534 v10037/345210/543012;v09781/\
    345210/543012 v09932/345210/543012;v09770/354120/534021 v09967/345210/543012;v05409/351024/324\
    051 v06256/453012/345201;v05421/351024/324051 v06263/453012/345201;v05435/351024/324051 v06291\
    /453012/345201;v05416/452013/342501 v06214/453012/345201;v08227/152043/302541 v08712/354021/35\
    4021;v08246/152043/302541 v08733/354021/354021;v08239/152043/302541 v08719/354021/354021;v0826\
    0/152043/302541 v08740/354021/354021;v08234/152043/302541 v08663/354021/354021;v09534/453021/3\
    54201 v09706/354120/534021;v09541/453021/354201 v09713/354120/534021;v09553/453021/354201 v096\
    92/345210/543012;v09548/453021/354201 v09678/354120/534021;v09513/453021/354201 v09638/354120/\
    534021;v09981/354120/534021 v10178/354120/534021;v09876/354120/534021 v10124/354120/534021;v09\
    988/354120/534021 v10185/354120/534021;v09953/354120/534021 v10164/345210/543012;v09918/354120\
    /534021 v10150/354120/534021;v09827/354120/534021 v10084/354120/534021"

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
    ";v07044 v08630;v07064 v08582;v07057 v08636;v09496 v09567;v09504 v09560;v09501 v09548;v09504 v0\
    9553;v09765 v09995;v09747 v09876;v09774 v10002;v09770 v09918;v09781 v09953;v05442 v06284;v0545\
    9 v06319;v05485 v06389;v05435 v06242;v08253 v08747;v08301 v08852;v08284 v08789;v08320 v08873;v\
    08260 v08698;v09567 v09720;v09593 v09725;v09586 v09678;v09560 v09692;v09527 v09652;v09995 v101\
    92;v09890 v10124;v10016 v10197;v09967 v10150;v09932 v10164;v09841 v10098"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/031245/023145 v08630/354012/345021;v07064/031245/023145 v08582/354012/345021;v07057/03\
    1245/023145 v08636/354012/345021;v09496/021453/021534 v09567/435201/453102;v09504/012543/01254\
    3 v09560/435201/453102;v09501/012543/012543 v09548/435201/453102;v09504/120354/201354 v09553/4\
    35201/453102;v09765/021453/021534 v09995/345210/543012;v09747/012543/012543 v09876/345210/5430\
    12;v09774/012543/012543 v10002/345210/543012;v09770/345210/543012 v09918/345210/543012;v09781/\
    354120/534021 v09953/345210/543012;v05442/351024/324051 v06284/453012/345201;v05459/452013/342\
    501 v06319/453012/345201;v05485/452013/342501 v06389/453012/345201;v05435/452013/342501 v06242\
    /453012/345201;v08253/152043/302541 v08747/354021/354021;v08301/152043/302541 v08852/354021/35\
    4021;v08284/152043/302541 v08789/354021/354021;v08320/152043/302541 v08873/354021/354021;v0826\
    0/354021/354021 v08698/354021/354021;v09567/453021/354201 v09720/354120/534021;v09593/453021/3\
    54201 v09725/345210/543012;v09586/354120/534021 v09678/345210/543012;v09560/354120/534021 v096\
    92/354120/534021;v09527/354120/534021 v09652/354120/534021;v09995/354120/534021 v10192/354120/\
    534021;v09890/354120/534021 v10124/345210/543012;v10016/354120/534021 v10197/345210/543012;v09\
    967/354120/534021 v10150/345210/543012;v09932/354120/534021 v10164/354120/534021;v09841/354120\
    /534021 v10098/354120/534021"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07091 v08570;v07084 v08589;v09496 v09607;v09492 v09600;v09496 v09567;v09504 v09593;v09785 v\
    10037;v09754 v09897;v09792 v10044;v09785 v09939;v09774 v09974;v05421 v06263;v05449 v06298;v054\
    59 v06326;v05421 v06221;v08239 v08719;v08279 v08775;v08274 v08761;v08284 v08782;v08239 v08670;\
    v09541 v09713;v09574 v09732;v09581 v09699;v09553 v09685;v09520 v09645;v09988 v10185;v09883 v10\
    131;v10009 v10204;v09960 v10171;v09925 v10157;v09834 v10091"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07091/031245/023145 v08570/354012/345021;v07084/031254/023154 v08589/354021/354021;v09496/5\
    43012/345210 v09607/435201/453102;v09492/201435/120435 v09600/435201/453102;v09496/201435/1204\
    35 v09567/345210/543012;v09504/201435/120435 v09593/345210/543012;v09785/021453/021534 v10037/\
    345210/543012;v09754/354120/534021 v09897/345210/543012;v09792/354120/534021 v10044/345210/543\
    012;v09785/345210/543012 v09939/345210/543012;v09774/354120/534021 v09974/345210/543012;v05421\
    /351024/324051 v06263/453012/345201;v05449/452013/342501 v06298/453012/345201;v05459/351024/32\
    4051 v06326/453012/345201;v05421/452013/342501 v06221/453012/345201;v08239/152043/302541 v0871\
    9/354021/354021;v08279/152043/302541 v08775/354021/354021;v08274/152043/302541 v08761/354021/3\
    54021;v08284/354021/354021 v08782/354021/354021;v08239/354021/354021 v08670/354021/354021;v095\
    41/453021/354201 v09713/354120/534021;v09574/453021/354201 v09732/354120/534021;v09581/453021/\
    354201 v09699/345210/543012;v09553/354120/534021 v09685/354120/534021;v09520/453021/354201 v09\
    645/354120/534021;v09988/354120/534021 v10185/354120/534021;v09883/354120/534021 v10131/354120\
    /534021;v10009/354120/534021 v10204/354120/534021;v09960/354120/534021 v10171/345210/543012;v0\
    9925/354120/534021 v10157/354120/534021;v09834/354120/534021 v10091/354120/534021"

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
    ";;;v07078 v08650;v09504 v09593;v09501 v09586;v09504 v09553;v09496 v09581;v09774 v10016;v0\
      9754 v09883;v09796 v10023;v09774 v09925;v09785 v09960;v05428 v06277;v05454 v06312;v0547\
      1 v06375;v05428 v06235;v08267 v08754;v08308 v08859;v08291 v08796;v08325 v08880;v08267 v0\
      8705;v09560 v09725;v09586 v09739;v09593 v09685;v09567 v09699;v09527 v09659;v10002 v10197\
      \x3bv09897 v10131;v10023 v10211;v09974 v10157;v09939 v10171;v09848 v10105"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07078/031245/023145 v08650/354012/345021;v09504/021453/021534 v09593/435201/453102;v09501/\
    210345/210345 v09586/435201/453102;v09504/210345/210345 v09553/345210/543012;v09496/210345/210\
    345 v09581/435201/453102;v09774/021453/021534 v10016/345210/543012;v09754/345210/543012 v09883\
    /345210/543012;v09796/354120/534021 v10023/345210/543012;v09774/345210/543012 v09925/345210/54\
    3012;v09785/354120/534021 v09960/345210/543012;v05428/351024/324051 v06277/453012/345201;v0545\
    4/452013/342501 v06312/453012/345201;v05471/351024/324051 v06375/453012/345201;v05428/452013/3\
    42501 v06235/453012/345201;v08267/152043/302541 v08754/354021/354021;v08308/152043/302541 v088\
    59/354021/354021;v08291/152043/302541 v08796/354021/354021;v08325/354021/354021 v08880/354021/\
    354021;v08267/354021/354021 v08705/354021/354021;v09560/453021/354201 v09725/354120/534021;v09\
    586/453021/354201 v09739/354120/534021;v09593/354120/534021 v09685/345210/543012;v09567/354120\
    /534021 v09699/354120/534021;v09527/453021/354201 v09659/354120/534021;v10002/354120/534021 v1\
    0197/354120/534021;v09897/354120/534021 v10131/345210/543012;v10023/354120/534021 v10211/35412\
    0/534021;v09974/354120/534021 v10157/345210/543012;v09939/354120/534021 v10171/354120/534021;v\
    09848/354120/534021 v10105/354120/534021"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07091 v08570;v07031 v08544;v07064 v08582;v07084 v08589;v09792 v10044;v09785 v09939;v0978\
    5 v10037;v09754 v09897;v09774 v09974;v05449 v06298;v05421 v06263;v05459 v06326;v05421 v06221;v\
    09574 v09732;v09581 v09699;v09541 v09713;v09553 v09685;v09520 v09645;v08274 v08761;v08239 v087\
    19;v08279 v08775;v08284 v08782;v08239 v08670;v10009 v10204;v09960 v10171;v09988 v10185;v09883 \
    v10131;v09925 v10157;v09834 v10091"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07091/301245/123045 v08570/534012/345120;v07031/301245/123045 v08544/534012/345120;v07064\
    /301254/123054 v08582/534021/354120;v07084/301254/123054 v08589/534021/354120;v09792/534120/53\
    4120 v10044/435210/543102;v09785/435210/543102 v09939/435210/543102;v09785/201453/120534 v1003\
    7/435210/543102;v09754/534120/534120 v09897/435210/543102;v09774/534120/534120 v09974/435210/5\
    43102;v05449/542013/342510 v06298/543012/345210;v05421/531024/324150 v06263/543012/345210;v054\
    59/531024/324150 v06326/543012/345210;v05421/542013/342510 v06221/543012/345210;v09574/543021/\
    354210 v09732/534120/534120;v09581/543021/354210 v09699/435210/543102;v09541/543021/354210 v09\
    713/534120/534120;v09553/534120/534120 v09685/534120/534120;v09520/543021/354210 v09645/534120\
    /534120;v08274/512043/312540 v08761/534021/354120;v08239/512043/312540 v08719/534021/354120;v0\
    8279/512043/312540 v08775/534021/354120;v08284/534021/354120 v08782/534021/354120;v08239/53402\
    1/354120 v08670/534021/354120;v10009/534120/534120 v10204/534120/534120;v09960/534120/534120 v\
    10171/435210/543102;v09988/534120/534120 v10185/534120/534120;v09883/534120/534120 v10131/5341\
    20/534120;v09925/534120/534120 v10157/534120/534120;v09834/534120/534120 v10091/534120/534120"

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
    ";;;;;v07011 v08538;v07017 v08556;v07024 v08563;v09785 v10037;v09781 v09932;v09758 v10030;v0974\
    7 v09890;v09770 v09967;v05421 v06263;v05409 v06256;v05435 v06291;v05416 v06214;v09541 v09713;v\
    09553 v09692;v09534 v09706;v09548 v09678;v09513 v09638;v08239 v08719;v08227 v08712;v08246 v087\
    33;v08260 v08740;v08234 v08663;v09988 v10185;v09953 v10164;v09981 v10178;v09876 v10124;v09918 \
    v10150;v09827 v10084"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07011/301245/123045 v08538/534012/345120;v07017/301254/123054 v08556/534021/354120;v0702\
    4/301254/123054 v08563/534021/354120;v09785/201453/120534 v10037/435210/543102;v09781/435210/5\
    43102 v09932/435210/543102;v09758/201453/120534 v10030/435210/543102;v09747/201453/120534 v098\
    90/435210/543102;v09770/534120/534120 v09967/435210/543102;v05421/531024/324150 v06263/543012/\
    345210;v05409/531024/324150 v06256/543012/345210;v05435/531024/324150 v06291/543012/345210;v05\
    416/542013/342510 v06214/543012/345210;v09541/543021/354210 v09713/534120/534120;v09553/543021\
    /354210 v09692/435210/543102;v09534/543021/354210 v09706/534120/534120;v09548/543021/354210 v0\
    9678/534120/534120;v09513/543021/354210 v09638/534120/534120;v08239/512043/312540 v08719/53402\
    1/354120;v08227/512043/312540 v08712/534021/354120;v08246/512043/312540 v08733/534021/354120;v\
    08260/512043/312540 v08740/534021/354120;v08234/512043/312540 v08663/534021/354120;v09988/5341\
    20/534120 v10185/534120/534120;v09953/534120/534120 v10164/435210/543102;v09981/534120/534120 \
    v10178/534120/534120;v09876/534120/534120 v10124/534120/534120;v09918/534120/534120 v10150/534\
    120/534120;v09827/534120/534120 v10084/534120/534120"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07044 v08630;v07057 v08636;v09774 v10002;v09770 v09918;v09765 v09995;v09747 v09876;v097\
    81 v09953;v05459 v06319;v05442 v06284;v05485 v06389;v05435 v06242;v09593 v09725;v09586 v09678;\
    v09567 v09720;v09560 v09692;v09527 v09652;v08284 v08789;v08253 v08747;v08301 v08852;v08320 v08\
    873;v08260 v08698;v10016 v10197;v09967 v10150;v09995 v10192;v09890 v10124;v09932 v10164;v0984\
    1 v10098"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07044/301245/123045 v08630/534012/345120;v07057/301245/123045 v08636/534012/345120;v097\
    74/102543/102543 v10002/435210/543102;v09770/435210/543102 v09918/435210/543102;v09765/201453/\
    120534 v09995/435210/543102;v09747/102543/102543 v09876/435210/543102;v09781/534120/534120 v09\
    953/435210/543102;v05459/542013/342510 v06319/543012/345210;v05442/531024/324150 v06284/543012\
    /345210;v05485/542013/342510 v06389/543012/345210;v05435/542013/342510 v06242/543012/345210;v0\
    9593/543021/354210 v09725/435210/543102;v09586/534120/534120 v09678/435210/543102;v09567/54302\
    1/354210 v09720/534120/534120;v09560/534120/534120 v09692/534120/534120;v09527/534120/534120 v\
    09652/534120/534120;v08284/512043/312540 v08789/534021/354120;v08253/512043/312540 v08747/5340\
    21/354120;v08301/512043/312540 v08852/534021/354120;v08320/512043/312540 v08873/534021/354120;\
    v08260/534021/354120 v08698/534021/354120;v10016/534120/534120 v10197/435210/543102;v09967/534\
    120/534120 v10150/435210/543102;v09995/534120/534120 v10192/534120/534120;v09890/534120/53412\
    0 v10124/435210/543102;v09932/534120/534120 v10164/534120/534120;v09841/534120/534120 v10098/5\
    34120/534120"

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
    ";;;;;;;v07078 v08650;v09796 v10023;v09774 v09925;v09774 v10016;v09754 v09883;v09785 v0996\
      0;v05454 v06312;v05428 v06277;v05471 v06375;v05428 v06235;v09586 v09739;v09593 v09685;v0\
      9560 v09725;v09567 v09699;v09527 v09659;v08291 v08796;v08267 v08754;v08308 v08859;v0832\
      5 v08880;v08267 v08705;v10023 v10211;v09974 v10157;v10002 v10197;v09897 v10131;v09939 v1\
      0171;v09848 v10105"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07078/301245/123045 v08650/534012/345120;v09796/534120/534120 v10023/435210/54310\
      2;v09774/435210/543102 v09925/435210/543102;v09774/201453/120534 v10016/435210/543102;v0\
      9754/435210/543102 v09883/435210/543102;v09785/534120/534120 v09960/435210/543102;v05454\
      /542013/342510 v06312/543012/345210;v05428/531024/324150 v06277/543012/345210;v05471/531\
      024/324150 v06375/543012/345210;v05428/542013/342510 v06235/543012/345210;v09586/543021/\
      354210 v09739/534120/534120;v09593/534120/534120 v09685/435210/543102;v09560/543021/3542\
      10 v09725/534120/534120;v09567/534120/534120 v09699/534120/534120;v09527/543021/354210 v\
      09659/534120/534120;v08291/512043/312540 v08796/534021/354120;v08267/512043/312540 v0875\
      4/534021/354120;v08308/512043/312540 v08859/534021/354120;v08325/534021/354120 v08880/53\
      4021/354120;v08267/534021/354120 v08705/534021/354120;v10023/534120/534120 v10211/534120\
      /534120;v09974/534120/534120 v10157/435210/543102;v10002/534120/534120 v10197/534120/534\
      120;v09897/534120/534120 v10131/435210/543102;v09939/534120/534120 v10171/534120/534120;\
      v09848/534120/534120 v10105/534120/534120"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10949 v11040;v10967 v11058;v07594 v07841;v0\
    7601 v07848;v07616 v07854;v07570 v07828;v10373 v10705;v10387 v10670;v10380 v10712;v10392 v1069\
    1;v10359 v10642;v10399 v10719;v10380 v10712;v10392 v10677;v10406 v10698;v10366 v10649;v11243 v\
    11468;v11156 v11381;v11250 v11475;v11163 v11388;v11189 v11414;v11108 v11333"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v10956/012534/012453 v11065/345201/453012;v10939/012543/012543 v11033/345210/543012;v1\
    0962/012534/012453 v11071/345201/453012;v10949/102543/102543 v11040/435210/543102;v10967/01254\
    3/012543 v11058/345210/543012;v07594/452013/342501 v07841/453102/435201;v07601/452013/342501 v\
    07848/453102/435201;v07616/452013/342501 v07854/453102/435201;v07570/452013/342501 v07828/4531\
    02/435201;v10373/354102/435021 v10705/345201/453012;v10387/354102/435021 v10670/345201/453012;\
    v10380/354102/435021 v10712/345201/453012;v10392/354102/435021 v10691/345201/453012;v10359/354\
    102/435021 v10642/345201/453012;v10399/534102/435120 v10719/435201/453102;v10380/534102/43512\
    0 v10712/435201/453102;v10392/435201/453102 v10677/435201/453102;v10406/534102/435120 v10698/4\
    35201/453102;v10366/534102/435120 v10649/435201/453102;v11243/345210/543012 v11468/345210/5430\
    12;v11156/345210/543012 v11381/345210/543012;v11250/345210/543012 v11475/345210/543012;v11163/\
    435210/543102 v11388/435210/543102;v11189/345210/543012 v11414/345210/543012;v11108/345210/543\
    012 v11333/345210/543012"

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
    ";;;;;;;;;v10933 v11015;v10949 v11040;v10946 v11021;v10949 v11026;v07607 v07801;v07612 v07808;v\
    07616 v07815;v07581 v07794;v10293 v10516;v10293 v10502;v10300 v10523;v10300 v10509;v10288 v104\
    95;v10347 v10572;v10340 v10565;v10326 v10551;v10333 v10558;v10319 v10544;v11216 v11441;v11135 \
    v11360;v11223 v11448;v11142 v11367;v11176 v11401;v11095 v11320"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v10933/012534/012453 v11015/345201/453012;v10949/012534/012453 v11040/345201/453\
      012;v10946/012534/012453 v11021/345201/453012;v10949/345201/453012 v11026/345201/453012;\
      v07607/453102/435201 v07801/453102/435201;v07612/453102/435201 v07808/453102/435201;v076\
      16/453102/435201 v07815/453102/435201;v07581/452013/342501 v07794/453102/435201;v10293/3\
      54102/435021 v10516/345201/453012;v10293/345201/453012 v10502/345201/453012;v10300/35410\
      2/435021 v10523/345201/453012;v10300/345201/453012 v10509/345201/453012;v10288/354102/43\
      5021 v10495/345201/453012;v10347/435201/453102 v10572/435201/453102;v10340/435201/45310\
      2 v10565/435201/453102;v10326/435201/453102 v10551/435201/453102;v10333/435201/453102 v1\
      0558/435201/453102;v10319/435201/453102 v10544/435201/453102;v11216/345210/543012 v11441\
      /345210/543012;v11135/345210/543012 v11360/345210/543012;v11223/345210/543012 v11448/345\
      210/543012;v11142/435210/543102 v11367/435210/543102;v11176/345210/543012 v11401/345210/\
      543012;v11095/345210/543012 v11320/345210/543012"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v10956 v11065;v10939 v11033;v10967 v11058;v07601 v07848;v07594 v07841;v07616 v07854;\
    v07570 v07828;v10380 v10712;v10392 v10677;v10399 v10719;v10406 v10698;v10366 v10649;v10380 v10\
    712;v10373 v10705;v10387 v10670;v10392 v10691;v10359 v10642;v11250 v11475;v11163 v11388;v1124\
    3 v11468;v11156 v11381;v11189 v11414;v11108 v11333"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v10956/102534/102453 v11065/435201/453102;v10939/102543/102543 v11033/435210/543102;\
    v10967/102543/102543 v11058/435210/543102;v07601/452013/342501 v07848/453102/435201;v07594/542\
    013/342510 v07841/543102/435210;v07616/542013/342510 v07854/543102/435210;v07570/542013/34251\
    0 v07828/543102/435210;v10380/354102/435021 v10712/345201/453012;v10392/345201/453012 v10677/3\
    45201/453012;v10399/354102/435021 v10719/345201/453012;v10406/354102/435021 v10698/345201/4530\
    12;v10366/354102/435021 v10649/345201/453012;v10380/534102/435120 v10712/435201/453102;v10373/\
    534102/435120 v10705/435201/453102;v10387/534102/435120 v10670/435201/453102;v10392/534102/435\
    120 v10691/435201/453102;v10359/534102/435120 v10642/435201/453102;v11250/345210/543012 v11475\
    /345210/543012;v11163/345210/543012 v11388/345210/543012;v11243/435210/543102 v11468/435210/54\
    3102;v11156/435210/543102 v11381/435210/543102;v11189/435210/543102 v11414/435210/543102;v1110\
    8/435210/543102 v11333/435210/543102"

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
    ";;;;;;;;;;;v10933 v11015;v10949 v11026;v07612 v07808;v07607 v07801;v07616 v07815;v07581 v\
      07794;v10340 v10565;v10326 v10551;v10347 v10572;v10333 v10558;v10319 v10544;v10300 v1052\
      3;v10293 v10516;v10293 v10502;v10300 v10509;v10288 v10495;v11223 v11448;v11142 v11367;v1\
      1216 v11441;v11135 v11360;v11176 v11401;v11095 v11320"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v10933/102534/102453 v11015/435201/453102;v10949/435201/453102 v11026/435201/4\
      53102;v07612/543102/435210 v07808/543102/435210;v07607/543102/435210 v07801/543102/43521\
      0;v07616/543102/435210 v07815/543102/435210;v07581/542013/342510 v07794/543102/435210;v1\
      0340/345201/453012 v10565/345201/453012;v10326/345201/453012 v10551/345201/453012;v10347\
      /345201/453012 v10572/345201/453012;v10333/345201/453012 v10558/345201/453012;v10319/345\
      201/453012 v10544/345201/453012;v10300/534102/435120 v10523/435201/453102;v10293/534102/\
      435120 v10516/435201/453102;v10293/435201/453102 v10502/435201/453102;v10300/435201/4531\
      02 v10509/435201/453102;v10288/534102/435120 v10495/435201/453102;v11223/435210/543102 v\
      11448/435210/543102;v11142/345210/543012 v11367/345210/543012;v11216/435210/543102 v1144\
      1/435210/543102;v11135/435210/543102 v11360/435210/543102;v11176/435210/543102 v11401/43\
      5210/543102;v11095/435210/543102 v11320/435210/543102"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock230.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v10962 v11053;v07581 v07768;v07581 v07768;v07588 v07775;v07577 v07762;v10326 v1060\
    7;v10340 v10593;v10333 v10614;v10347 v10600;v10319 v10586;v10333 v10614;v10326 v10607;v10340 v\
    10593;v10347 v10600;v10319 v10586;v11236 v11461;v11149 v11374;v11236 v11461;v11149 v11374;v111\
    83 v11408;v11102 v11327"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v10962/345201/453012 v11053/345201/453012;v07581/453102/435201 v07768/453102/43520\
    1;v07581/543102/435210 v07768/543102/435210;v07588/453102/435201 v07775/453102/435201;v07577/4\
    53102/435201 v07762/453102/435201;v10326/354102/435021 v10607/345201/453012;v10340/354102/4350\
    21 v10593/345201/453012;v10333/354102/435021 v10614/345201/453012;v10347/354102/435021 v10600/\
    345201/453012;v10319/354102/435021 v10586/345201/453012;v10333/534102/435120 v10614/435201/453\
    102;v10326/534102/435120 v10607/435201/453102;v10340/534102/435120 v10593/435201/453102;v10347\
    /534102/435120 v10600/435201/453102;v10319/534102/435120 v10586/435201/453102;v11236/345210/54\
    3012 v11461/345210/543012;v11149/345210/543012 v11374/345210/543012;v11236/435210/543102 v1146\
    1/435210/543102;v11149/435210/543102 v11374/435210/543102;v11183/345210/543012 v11408/345210/5\
    43012;v11102/345210/543012 v11327/345210/543012"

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
    ";;;;;;;;;;;;;v04098 v04596;v04104 v04602;v04109 v04613;v04079 v04571;v05581 v06508;v05602 v065\
    36;v05588 v06515;v05595 v06529;v05504 v06417;v05616 v06550;v05588 v06515;v05630 v06571;v05623 \
    v06564;v05511 v06424;v07678 v08041;v07691 v08001;v07685 v08048;v07696 v08008;v07665 v07968;v07\
    637 v07898"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v04098/451023/324501 v04596/453012/345201;v04104/451023/324501 v04602/453012/3452\
    01;v04109/451032/325401 v04613/453021/354201;v04079/451032/325401 v04571/453021/354201;v05581/\
    452031/352401 v06508/453021/354201;v05602/452031/352401 v06536/453021/354201;v05588/452031/352\
    401 v06515/453021/354201;v05595/452031/352401 v06529/453021/354201;v05504/452031/352401 v06417\
    /453021/354201;v05616/542031/352410 v06550/543021/354210;v05588/542031/352410 v06515/543021/35\
    4210;v05630/542031/352410 v06571/543021/354210;v05623/542031/352410 v06564/543021/354210;v0551\
    1/542031/352410 v06424/543021/354210;v07678/452031/352401 v08041/453120/534201;v07691/452031/3\
    52401 v08001/453120/534201;v07685/452031/352401 v08048/453120/534201;v07696/452031/352401 v080\
    08/543120/534210;v07665/453120/534201 v07968/453120/534201;v07637/452031/352401 v07898/453120/\
    534201"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v04098 v04596;v04109 v04613;v04079 v04571;v05588 v06515;v05630 v06571;v05616 v06\
    550;v05623 v06564;v05511 v06424;v05588 v06515;v05581 v06508;v05602 v06536;v05595 v06529;v0550\
    4 v06417;v07685 v08048;v07696 v08008;v07678 v08041;v07691 v08001;v07665 v07968;v07637 v07898"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v04098/541023/324510 v04596/543012/345210;v04109/541032/325410 v04613/543021/354\
    210;v04079/541032/325410 v04571/543021/354210;v05588/452031/352401 v06515/453021/354201;v05630\
    /452031/352401 v06571/453021/354201;v05616/452031/352401 v06550/453021/354201;v05623/452031/35\
    2401 v06564/453021/354201;v05511/452031/352401 v06424/453021/354201;v05588/542031/352410 v0651\
    5/543021/354210;v05581/542031/352410 v06508/543021/354210;v05602/542031/352410 v06536/543021/3\
    54210;v05595/542031/352410 v06529/543021/354210;v05504/542031/352410 v06417/543021/354210;v076\
    85/452031/352401 v08048/453120/534201;v07696/542031/352410 v08008/453120/534201;v07678/542031/\
    352410 v08041/543120/534210;v07691/542031/352410 v08001/543120/534210;v07665/543120/534210 v07\
    968/543120/534210;v07637/542031/352410 v07898/543120/534210"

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
    ";;;;;;;;;;;;;;;v04122 v04637;v04092 v04590;v05609 v06543;v05672 v06641;v05637 v06578;v05658 v0\
    6627;v05532 v06452;v05637 v06578;v05609 v06543;v05672 v06641;v05658 v06627;v05532 v06452;v0770\
    0 v08054;v07700 v08015;v07700 v08054;v07700 v08015;v07672 v07975;v07644 v07905"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v04122/451023/324501 v04637/453012/345201;v04092/451032/325401 v04590/453021/35\
    4201;v05609/452031/352401 v06543/453021/354201;v05672/452031/352401 v06641/453021/354201;v0563\
    7/452031/352401 v06578/453021/354201;v05658/452031/352401 v06627/453021/354201;v05532/452031/3\
    52401 v06452/453021/354201;v05637/542031/352410 v06578/543021/354210;v05609/542031/352410 v065\
    43/543021/354210;v05672/542031/352410 v06641/543021/354210;v05658/542031/352410 v06627/543021/\
    354210;v05532/542031/352410 v06452/543021/354210;v07700/452031/352401 v08054/453120/534201;v07\
    700/453120/534201 v08015/453120/534201;v07700/542031/352410 v08054/543120/534210;v07700/543120\
    /534210 v08015/543120/534210;v07672/453120/534201 v07975/453120/534201;v07644/452031/352401 v0\
    7905/453120/534201"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v04074 v04566;v05546 v06466;v05567 v06494;v05553 v06473;v05560 v06487;v05497 v\
    06410;v05553 v06473;v05546 v06466;v05567 v06494;v05560 v06487;v05497 v06410;v07654 v08028;v076\
    65 v07994;v07654 v08028;v07665 v07994;v07661 v07962;v07631 v07892"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v04074/451023/324501 v04566/453012/345201;v05546/452031/352401 v06466/453021/3\
    54201;v05567/452031/352401 v06494/453021/354201;v05553/452031/352401 v06473/453021/354201;v055\
    60/452031/352401 v06487/453021/354201;v05497/452031/352401 v06410/453021/354201;v05553/542031/\
    352410 v06473/543021/354210;v05546/542031/352410 v06466/543021/354210;v05567/542031/352410 v06\
    494/543021/354210;v05560/542031/352410 v06487/543021/354210;v05497/542031/352410 v06410/543021\
    /354210;v07654/452031/352401 v08028/453120/534201;v07665/452031/352401 v07994/453120/534201;v0\
    7654/542031/352410 v08028/543120/534210;v07665/542031/352410 v07994/543120/534210;v07661/45203\
    1/352401 v07962/453120/534201;v07631/452031/352401 v07892/453120/534201"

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
    ";;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08411 v08995;v08350 v08921;v09666 \
    v10247;v09673 v10254;v09685 v10264;v09678 v10259;v09624 v10226;v10656 v10891;v10502 v10811;v10\
    663 v10898;v10593 v10858;v10551 v10844;v10446 v10766"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08392/354012/345021 v08970/354012/345021;v08404/354021/354021 v08988/354021/\
    354021;v08398/354012/345021 v08976/354012/345021;v08411/354021/354021 v08995/354021/354021;v08\
    350/354021/354021 v08921/354021/354021;v09666/453021/354201 v10247/453021/354201;v09673/543012\
    /345210 v10254/543012/345210;v09685/453021/354201 v10264/453021/354201;v09678/453021/354201 v1\
    0259/453021/354201;v09624/453021/354201 v10226/453021/354201;v10656/354120/534021 v10891/35412\
    0/534021;v10502/354120/534021 v10811/354120/534021;v10663/354120/534021 v10898/354120/534021;v\
    10593/354120/534021 v10858/345210/543012;v10551/354120/534021 v10844/354120/534021;v10446/3541\
    20/534021 v10766/354120/534021"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08452 v09062;v08424 v09014;v08458 v09068;v08378 v08956;v09699 v10271;v0968\
    5 v10264;v09739 v10259;v09725 v10264;v09659 v10240;v10670 v10905;v10516 v10811;v10691 v10910;v\
    10607 v10844;v10565 v10858;v10460 v10780"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08452/354012/345021 v09062/354012/345021;v08424/354012/345021 v09014/354012\
    /345021;v08458/354012/345021 v09068/354012/345021;v08378/354021/354021 v08956/354021/354021;v0\
    9699/453021/354201 v10271/453021/354201;v09685/543012/345210 v10264/543012/345210;v09739/54301\
    2/345210 v10259/345210/543012;v09725/453021/354201 v10264/435201/453102;v09659/453021/354201 v\
    10240/354120/534021;v10670/354120/534021 v10905/354120/534021;v10516/354120/534021 v10811/3452\
    10/543012;v10691/354120/534021 v10910/345210/543012;v10607/354120/534021 v10844/345210/543012;\
    v10565/354120/534021 v10858/354120/534021;v10460/354120/534021 v10780/354120/534021"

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
    ";;;;;;;;;;;;;;;;;;;v08418 v09002;v08431 v09021;v08357 v08928;v09673 v10254;v09666 v10247;v0969\
    9 v10271;v09692 v10264;v09631 v10233;v10663 v10898;v10509 v10818;v10684 v10917;v10600 v10865;v\
    10558 v10851;v10453 v10773"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08418/354012/345021 v09002/354012/345021;v08431/354021/354021 v09021/\
      354021/354021;v08357/354021/354021 v08928/354021/354021;v09673/543012/345210 v10254/5430\
      12/345210;v09666/543012/345210 v10247/543012/345210;v09699/543012/345210 v10271/543012/3\
      45210;v09692/543012/345210 v10264/354120/534021;v09631/453021/354201 v10233/453021/35420\
      1;v10663/354120/534021 v10898/354120/534021;v10509/354120/534021 v10818/354120/534021;v1\
      0684/354120/534021 v10917/354120/534021;v10600/354120/534021 v10865/345210/543012;v10558\
      /354120/534021 v10851/354120/534021;v10453/354120/534021 v10773/354120/534021"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08472 v09082;v08385 v08963;v09692 v10264;v09678 v10259;v09725 v10264;v097\
    20 v10271;v09652 v10240;v10677 v10910;v10523 v10818;v10698 v10924;v10614 v10851;v10572 v10865;\
    v10467 v10787"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08472/354012/345021 v09082/354012/345021;v08385/354021/354021 v08963/3540\
    21/354021;v09692/453021/354201 v10264/534102/435120;v09678/543012/345210 v10259/543012/345210;\
    v09725/543012/345210 v10264/345210/543012;v09720/543012/345210 v10271/534102/435120;v09652/453\
    021/354201 v10240/453021/354201;v10677/354120/534021 v10910/354120/534021;v10523/354120/53402\
    1 v10818/345210/543012;v10698/354120/534021 v10924/354120/534021;v10614/354120/534021 v10851/3\
    45210/543012;v10572/354120/534021 v10865/354120/534021;v10467/354120/534021 v10787/354120/5340\
    21"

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
    ";;;;;;;;;;;;;;;;;;;;;v08344 v08915;v09631 v10233;v09624 v10226;v09659 v10240;v09652 v10240;v09\
    619 v10221;v10628 v10877;v10495 v10806;v10635 v10884;v10586 v10837;v10544 v10837;v10439 v10759"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08344/354012/345021 v08915/354012/345021;v09631/543012/345210 v1023\
      3/543012/345210;v09624/543012/345210 v10226/543012/345210;v09659/543012/345210 v10240/53\
      4102/435120;v09652/543012/345210 v10240/543012/345210;v09619/543012/345210 v10221/543012\
      /345210;v10628/354120/534021 v10877/354120/534021;v10495/354120/534021 v10806/354120/534\
      021;v10635/354120/534021 v10884/354120/534021;v10586/354120/534021 v10837/345210/543012;\
      v10544/354120/534021 v10837/354120/534021;v10439/354120/534021 v10759/354120/534021"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08424 v09014;v08431 v09021;v08357 v08928;v1\
    0684 v10917;v10600 v10865;v10663 v10898;v10509 v10818;v10558 v10851;v10453 v10773"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/534012/345120 v09002/534012/345120;v08398/534012/345120 v08976/53\
    4012/345120;v08424/534021/354120 v09014/534021/354120;v08431/534021/354120 v09021/534021/35412\
    0;v08357/534021/354120 v08928/534021/354120;v10684/534120/534120 v10917/534120/534120;v10600/5\
    34120/534120 v10865/435210/543102;v10663/534120/534120 v10898/534120/534120;v10509/534120/5341\
    20 v10818/534120/534120;v10558/534120/534120 v10851/534120/534120;v10453/534120/534120 v10773/\
    534120/534120"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08411 v08995;v08350 v08921;v10663 v10898;v\
    10593 v10858;v10656 v10891;v10502 v10811;v10551 v10844;v10446 v10766"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08392/534012/345120 v08970/534012/345120;v08404/534021/354120 v08988/5\
    34021/354120;v08411/534021/354120 v08995/534021/354120;v08350/534021/354120 v08921/534021/3541\
    20;v10663/534120/534120 v10898/534120/534120;v10593/534120/534120 v10858/435210/543102;v10656/\
    534120/534120 v10891/534120/534120;v10502/534120/534120 v10811/534120/534120;v10551/534120/534\
    120 v10844/534120/534120;v10446/534120/534120 v10766/534120/534120"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock230.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v08458 v09068;v08378 v08956;v10691 v10910;v10607 v10844;\
    v10670 v10905;v10516 v10811;v10565 v10858;v10460 v10780"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08452/534012/345120 v09062/534012/345120;v08458/534012/345120 v09068/\
    534012/345120;v08378/534021/354120 v08956/534021/354120;v10691/534120/534120 v10910/435210/543\
    102;v10607/534120/534120 v10844/435210/543102;v10670/534120/534120 v10905/534120/534120;v10516\
    /534120/534120 v10811/435210/543102;v10565/534120/534120 v10858/534120/534120;v10460/534120/53\
    4120 v10780/534120/534120"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08385 v08963;v10698 v10924;v10614 v10851;v10677 v\
      10910;v10523 v10818;v10572 v10865;v10467 v10787"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08472/534012/345120 v09082/534012/345120;v08385/534021/354120 v08963\
    /534021/354120;v10698/534120/534120 v10924/534120/534120;v10614/534120/534120 v10851/435210/54\
    3102;v10677/534120/534120 v10910/534120/534120;v10523/534120/534120 v10818/435210/543102;v1057\
    2/534120/534120 v10865/534120/534120;v10467/534120/534120 v10787/534120/534120"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v10635 v10884;v10586 v10837;v10628 v10877;v10495 v1080\
    6;v10544 v10837;v10439 v10759"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344/534012/345120 v08915/534012/345120;v10635/534120/534120 v1088\
    4/534120/534120;v10586/534120/534120 v10837/435210/543102;v10628/534120/534120 v10877/534120/5\
    34120;v10495/534120/534120 v10806/534120/534120;v10544/534120/534120 v10837/534120/534120;v104\
    39/534120/534120 v10759/534120/534120"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11570 v11725;v11588 v117\
    43;v11518 v11673"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/345201/453012 v11750/345201/453012;v11563/345210/543012 v117\
    18/345210/543012;v11601/345201/453012 v11756/345201/453012;v11570/435210/543102 v11725/435210/\
    543102;v11588/345210/543012 v11743/345210/543012;v11518/345210/543012 v11673/345210/543012"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11551 v11706;v11556 v11711;v11505 v11\
    660"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/345201/453012 v11700/345201/453012;v11570/345201/453012 v11\
    725/345201/453012;v11551/345201/453012 v11706/345201/453012;v11556/345201/453012 v11711/345201\
    /453012;v11505/345210/543012 v11660/345210/543012"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11588 v11743;v11518 v11673"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/435201/453102 v11750/435201/453102;v11563/435210/543102 v1\
    1718/435210/543102;v11588/435210/543102 v11743/435210/543102;v11518/435210/543102 v11673/43521\
    0/543102"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11556 v11711;v11505 v11660"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/435201/453102 v11700/435201/453102;v11556/435201/453102 v\
    11711/435201/453102;v11505/435210/543102 v11660/435210/543102"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11512 v11667"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/345201/453012 v11738/345201/453012;v11512/345210/543012 \
    v11667/345210/543012"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block230.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/345201/453012 v11655/345201/453012"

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

end EN.Certificate.ReplayGluingRows.Block230.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block230 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block230



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block230.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block230.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block230.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block230.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block230.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block230.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block230.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block230.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block230
end
end
