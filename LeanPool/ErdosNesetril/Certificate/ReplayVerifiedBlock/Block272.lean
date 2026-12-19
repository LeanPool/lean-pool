/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block232.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block241Matrix

/-! Check gluing witnesses and assemble the verified table for block 272. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock272.B0000 -/
section
/- ENReplay.Batches.GluingBlock272.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07024 v08563;v07031 v08544;v09492 v09600;v09501 v09586;v09496 v09\
    607;v09504 v09560;v09758 v10030;v09747 v09890;v09770 v09967;v09785 v10037;v09781 v09932;v0540\
    9 v06256;v05435 v06291;v05421 v06263;v05416 v06214;v08227 v08712;v08246 v08733;v08260 v08740;v\
    08239 v08719;v08234 v08663;v09534 v09706;v09548 v09678;v09541 v09713;v09553 v09692;v09513 v096\
    38;v09981 v10178;v09876 v10124;v09918 v10150;v09988 v10185;v09953 v10164;v09827 v10084"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/013245/013245 v08538/345012/345012;v07017/013254/013254 v08556/345021/354012;v07024/013\
    254/013254 v08563/345021/354012;v07031/013245/013245 v08544/345012/345012;v09492/012453/01253\
    4 v09600/354210/543021;v09501/102354/102354 v09586/354210/543021;v09496/534012/345120 v09607/4\
    53201/453201;v09504/120534/201453 v09560/354210/543021;v09758/012453/012534 v10030/354210/5430\
    21;v09747/012453/012534 v09890/354210/543021;v09770/345120/534012 v09967/354210/543021;v09785/\
    012453/012534 v10037/354210/543021;v09781/354210/543021 v09932/354210/543021;v05409/315024/314\
    052 v06256/435012/345102;v05435/315024/314052 v06291/435012/345102;v05421/315024/314052 v06263\
    /435012/345102;v05416/425013/341502 v06214/435012/345102;v08227/125043/301542 v08712/345021/35\
    4012;v08246/125043/301542 v08733/345021/354012;v08260/125043/301542 v08740/345021/354012;v0823\
    9/125043/301542 v08719/345021/354012;v08234/125043/301542 v08663/345021/354012;v09534/435021/3\
    54102 v09706/345120/534012;v09548/435021/354102 v09678/345120/534012;v09541/435021/354102 v097\
    13/345120/534012;v09553/435021/354102 v09692/354210/543021;v09513/435021/354102 v09638/345120/\
    534012;v09981/345120/534012 v10178/345120/534012;v09876/345120/534012 v10124/345120/534012;v09\
    918/345120/534012 v10150/345120/534012;v09988/345120/534012 v10185/345120/534012;v09953/345120\
    /534012 v10164/354210/543021;v09827/345120/534012 v10084/345120/534012"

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
    ";v07044 v08630;v07057 v08636;v07064 v08582;v09496 v09567;v09504 v09553;v09504 v09560;v09501 v0\
    9548;v09765 v09995;v09747 v09876;v09781 v09953;v09774 v10002;v09770 v09918;v05442 v06284;v0548\
    5 v06389;v05459 v06319;v05435 v06242;v08253 v08747;v08301 v08852;v08320 v08873;v08284 v08789;v\
    08260 v08698;v09567 v09720;v09560 v09692;v09593 v09725;v09586 v09678;v09527 v09652;v09995 v101\
    92;v09890 v10124;v09932 v10164;v10016 v10197;v09967 v10150;v09841 v10098"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/013245/013245 v08630/345012/345012;v07057/013245/013245 v08636/345012/345012;v07064/01\
    3245/013245 v08582/345012/345012;v09496/012453/012534 v09567/453201/453201;v09504/102354/10235\
    4 v09553/453201/453201;v09504/021543/021543 v09560/453201/453201;v09501/021543/021543 v09548/4\
    53201/453201;v09765/012453/012534 v09995/354210/543021;v09747/021543/021543 v09876/354210/5430\
    21;v09781/345120/534012 v09953/354210/543021;v09774/021543/021543 v10002/354210/543021;v09770/\
    354210/543021 v09918/354210/543021;v05442/315024/314052 v06284/435012/345102;v05485/425013/341\
    502 v06389/435012/345102;v05459/425013/341502 v06319/435012/345102;v05435/425013/341502 v06242\
    /435012/345102;v08253/125043/301542 v08747/345021/354012;v08301/125043/301542 v08852/345021/35\
    4012;v08320/125043/301542 v08873/345021/354012;v08284/125043/301542 v08789/345021/354012;v0826\
    0/345021/354012 v08698/345021/354012;v09567/435021/354102 v09720/345120/534012;v09560/345120/5\
    34012 v09692/345120/534012;v09593/435021/354102 v09725/354210/543021;v09586/345120/534012 v096\
    78/354210/543021;v09527/345120/534012 v09652/345120/534012;v09995/345120/534012 v10192/345120/\
    534012;v09890/345120/534012 v10124/354210/543021;v09932/345120/534012 v10164/345120/534012;v10\
    016/345120/534012 v10197/354210/543021;v09967/345120/534012 v10150/354210/543021;v09841/345120\
    /534012 v10098/345120/534012"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07078 v08650;v07084 v08589;v09504 v09593;v09496 v09581;v09501 v09586;v09504 v09553;v09774 v\
    10016;v09754 v09883;v09785 v09960;v09796 v10023;v09774 v09925;v05428 v06277;v05471 v06375;v054\
    54 v06312;v05428 v06235;v08267 v08754;v08308 v08859;v08325 v08880;v08291 v08796;v08267 v08705;\
    v09560 v09725;v09567 v09699;v09586 v09739;v09593 v09685;v09527 v09659;v10002 v10197;v09897 v10\
    131;v09939 v10171;v10023 v10211;v09974 v10157;v09848 v10105"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07078/013245/013245 v08650/345012/345012;v07084/013245/013245 v08589/345012/345012;v09504/0\
    12453/012534 v09593/453201/453201;v09496/201345/120345 v09581/453201/453201;v09501/201345/1203\
    45 v09586/453201/453201;v09504/201345/120345 v09553/354210/543021;v09774/012453/012534 v10016/\
    354210/543021;v09754/354210/543021 v09883/354210/543021;v09785/345120/534012 v09960/354210/543\
    021;v09796/345120/534012 v10023/354210/543021;v09774/354210/543021 v09925/354210/543021;v05428\
    /315024/314052 v06277/435012/345102;v05471/315024/314052 v06375/435012/345102;v05454/425013/34\
    1502 v06312/435012/345102;v05428/425013/341502 v06235/435012/345102;v08267/125043/301542 v0875\
    4/345021/354012;v08308/125043/301542 v08859/345021/354012;v08325/345021/354012 v08880/345021/3\
    54012;v08291/125043/301542 v08796/345021/354012;v08267/345021/354012 v08705/345021/354012;v095\
    60/435021/354102 v09725/345120/534012;v09567/345120/534012 v09699/345120/534012;v09586/435021/\
    354102 v09739/345120/534012;v09593/345120/534012 v09685/354210/543021;v09527/435021/354102 v09\
    659/345120/534012;v10002/345120/534012 v10197/345120/534012;v09897/345120/534012 v10131/354210\
    /543021;v09939/345120/534012 v10171/345120/534012;v10023/345120/534012 v10211/345120/534012;v0\
    9974/345120/534012 v10157/354210/543021;v09848/345120/534012 v10105/345120/534012"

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
    ";;;v07091 v08570;v09496 v09607;v09504 v09593;v09492 v09600;v09496 v09567;v09785 v10037;v0\
      9754 v09897;v09774 v09974;v09792 v10044;v09785 v09939;v05421 v06263;v05459 v06326;v0544\
      9 v06298;v05421 v06221;v08239 v08719;v08279 v08775;v08284 v08782;v08274 v08761;v08239 v0\
      8670;v09541 v09713;v09553 v09685;v09574 v09732;v09581 v09699;v09520 v09645;v09988 v10185\
      \x3bv09883 v10131;v09925 v10157;v10009 v10204;v09960 v10171;v09834 v10091"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07091/013245/013245 v08570/345012/345012;v09496/534012/345120 v09607/453201/453201;v09504/\
    210435/210435 v09593/354210/543021;v09492/210435/210435 v09600/453201/453201;v09496/210435/210\
    435 v09567/354210/543021;v09785/012453/012534 v10037/354210/543021;v09754/345120/534012 v09897\
    /354210/543021;v09774/345120/534012 v09974/354210/543021;v09792/345120/534012 v10044/354210/54\
    3021;v09785/354210/543021 v09939/354210/543021;v05421/315024/314052 v06263/435012/345102;v0545\
    9/315024/314052 v06326/435012/345102;v05449/425013/341502 v06298/435012/345102;v05421/425013/3\
    41502 v06221/435012/345102;v08239/125043/301542 v08719/345021/354012;v08279/125043/301542 v087\
    75/345021/354012;v08284/345021/354012 v08782/345021/354012;v08274/125043/301542 v08761/345021/\
    354012;v08239/345021/354012 v08670/345021/354012;v09541/435021/354102 v09713/345120/534012;v09\
    553/345120/534012 v09685/345120/534012;v09574/435021/354102 v09732/345120/534012;v09581/435021\
    /354102 v09699/354210/543021;v09520/435021/354102 v09645/345120/534012;v09988/345120/534012 v1\
    0185/345120/534012;v09883/345120/534012 v10131/345120/534012;v09925/345120/534012 v10157/34512\
    0/534012;v10009/345120/534012 v10204/345120/534012;v09960/345120/534012 v10171/354210/543021;v\
    09834/345120/534012 v10091/345120/534012"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07091 v08570;v07084 v08589;v07031 v08544;v07064 v08582;v09792 v10044;v09785 v09939;v0977\
    4 v09974;v09785 v10037;v09754 v09897;v05449 v06298;v05459 v06326;v05421 v06263;v05421 v06221;v\
    09574 v09732;v09581 v09699;v09553 v09685;v09541 v09713;v09520 v09645;v08274 v08761;v08284 v087\
    82;v08239 v08719;v08279 v08775;v08239 v08670;v10009 v10204;v09960 v10171;v09925 v10157;v09988 \
    v10185;v09883 v10131;v09834 v10091"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07091/310245/213045 v08570/543012/345210;v07084/310254/213054 v08589/543021/354210;v07031\
    /310245/213045 v08544/543012/345210;v07064/310254/213054 v08582/543021/354210;v09792/543120/53\
    4210 v10044/453210/543201;v09785/453210/543201 v09939/453210/543201;v09774/543120/534210 v0997\
    4/453210/543201;v09785/210453/210534 v10037/453210/543201;v09754/543120/534210 v09897/453210/5\
    43201;v05449/524013/341520 v06298/534012/345120;v05459/513024/314250 v06326/534012/345120;v054\
    21/513024/314250 v06263/534012/345120;v05421/524013/341520 v06221/534012/345120;v09574/534021/\
    354120 v09732/543120/534210;v09581/534021/354120 v09699/453210/543201;v09553/543120/534210 v09\
    685/543120/534210;v09541/534021/354120 v09713/543120/534210;v09520/534021/354120 v09645/543120\
    /534210;v08274/521043/321540 v08761/543021/354210;v08284/543021/354210 v08782/543021/354210;v0\
    8239/521043/321540 v08719/543021/354210;v08279/521043/321540 v08775/543021/354210;v08239/54302\
    1/354210 v08670/543021/354210;v10009/543120/534210 v10204/543120/534210;v09960/543120/534210 v\
    10171/453210/543201;v09925/543120/534210 v10157/543120/534210;v09988/543120/534210 v10185/5431\
    20/534210;v09883/543120/534210 v10131/543120/534210;v09834/543120/534210 v10091/543120/534210"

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
    ";;;;;v07078 v08650;v07024 v08563;v07057 v08636;v09796 v10023;v09774 v09925;v09785 v09960;v0977\
    4 v10016;v09754 v09883;v05454 v06312;v05471 v06375;v05428 v06277;v05428 v06235;v09586 v09739;v\
    09593 v09685;v09567 v09699;v09560 v09725;v09527 v09659;v08291 v08796;v08325 v08880;v08267 v087\
    54;v08308 v08859;v08267 v08705;v10023 v10211;v09974 v10157;v09939 v10171;v10002 v10197;v09897 \
    v10131;v09848 v10105"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07078/310245/213045 v08650/543012/345210;v07024/310245/213045 v08563/543012/345210;v0705\
    7/310254/213054 v08636/543021/354210;v09796/543120/534210 v10023/453210/543201;v09774/453210/5\
    43201 v09925/453210/543201;v09785/543120/534210 v09960/453210/543201;v09774/210453/210534 v100\
    16/453210/543201;v09754/453210/543201 v09883/453210/543201;v05454/524013/341520 v06312/534012/\
    345120;v05471/513024/314250 v06375/534012/345120;v05428/513024/314250 v06277/534012/345120;v05\
    428/524013/341520 v06235/534012/345120;v09586/534021/354120 v09739/543120/534210;v09593/543120\
    /534210 v09685/453210/543201;v09567/543120/534210 v09699/543120/534210;v09560/534021/354120 v0\
    9725/543120/534210;v09527/534021/354120 v09659/543120/534210;v08291/521043/321540 v08796/54302\
    1/354210;v08325/543021/354210 v08880/543021/354210;v08267/521043/321540 v08754/543021/354210;v\
    08308/521043/321540 v08859/543021/354210;v08267/543021/354210 v08705/543021/354210;v10023/5431\
    20/534210 v10211/543120/534210;v09974/543120/534210 v10157/453210/543201;v09939/543120/534210 \
    v10171/543120/534210;v10002/543120/534210 v10197/543120/534210;v09897/543120/534210 v10131/453\
    210/543201;v09848/543120/534210 v10105/543120/534210"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07011 v08538;v07017 v08556;v09785 v10037;v09781 v09932;v09770 v09967;v09758 v10030;v097\
    47 v09890;v05421 v06263;v05435 v06291;v05409 v06256;v05416 v06214;v09541 v09713;v09553 v09692;\
    v09548 v09678;v09534 v09706;v09513 v09638;v08239 v08719;v08260 v08740;v08227 v08712;v08246 v08\
    733;v08234 v08663;v09988 v10185;v09953 v10164;v09918 v10150;v09981 v10178;v09876 v10124;v0982\
    7 v10084"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07011/310245/213045 v08538/543012/345210;v07017/310254/213054 v08556/543021/354210;v097\
    85/210453/210534 v10037/453210/543201;v09781/453210/543201 v09932/453210/543201;v09770/543120/\
    534210 v09967/453210/543201;v09758/210453/210534 v10030/453210/543201;v09747/210453/210534 v09\
    890/453210/543201;v05421/513024/314250 v06263/534012/345120;v05435/513024/314250 v06291/534012\
    /345120;v05409/513024/314250 v06256/534012/345120;v05416/524013/341520 v06214/534012/345120;v0\
    9541/534021/354120 v09713/543120/534210;v09553/534021/354120 v09692/453210/543201;v09548/53402\
    1/354120 v09678/543120/534210;v09534/534021/354120 v09706/543120/534210;v09513/534021/354120 v\
    09638/543120/534210;v08239/521043/321540 v08719/543021/354210;v08260/521043/321540 v08740/5430\
    21/354210;v08227/521043/321540 v08712/543021/354210;v08246/521043/321540 v08733/543021/354210;\
    v08234/521043/321540 v08663/543021/354210;v09988/543120/534210 v10185/543120/534210;v09953/543\
    120/534210 v10164/453210/543201;v09918/543120/534210 v10150/543120/534210;v09981/543120/53421\
    0 v10178/543120/534210;v09876/543120/534210 v10124/543120/534210;v09827/543120/534210 v10084/5\
    43120/534210"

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
    ";;;;;;;v07044 v08630;v09774 v10002;v09770 v09918;v09781 v09953;v09765 v09995;v09747 v0987\
      6;v05459 v06319;v05485 v06389;v05442 v06284;v05435 v06242;v09593 v09725;v09586 v09678;v0\
      9560 v09692;v09567 v09720;v09527 v09652;v08284 v08789;v08320 v08873;v08253 v08747;v0830\
      1 v08852;v08260 v08698;v10016 v10197;v09967 v10150;v09932 v10164;v09995 v10192;v09890 v1\
      0124;v09841 v10098"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07044/310245/213045 v08630/543012/345210;v09774/120543/201543 v10002/453210/54320\
      1;v09770/453210/543201 v09918/453210/543201;v09781/543120/534210 v09953/453210/543201;v0\
      9765/210453/210534 v09995/453210/543201;v09747/120543/201543 v09876/453210/543201;v05459\
      /524013/341520 v06319/534012/345120;v05485/524013/341520 v06389/534012/345120;v05442/513\
      024/314250 v06284/534012/345120;v05435/524013/341520 v06242/534012/345120;v09593/534021/\
      354120 v09725/453210/543201;v09586/543120/534210 v09678/453210/543201;v09560/543120/5342\
      10 v09692/543120/534210;v09567/534021/354120 v09720/543120/534210;v09527/543120/534210 v\
      09652/543120/534210;v08284/521043/321540 v08789/543021/354210;v08320/521043/321540 v0887\
      3/543021/354210;v08253/521043/321540 v08747/543021/354210;v08301/521043/321540 v08852/54\
      3021/354210;v08260/543021/354210 v08698/543021/354210;v10016/543120/534210 v10197/453210\
      /543201;v09967/543120/534210 v10150/453210/543201;v09932/543120/534210 v10164/543120/534\
      210;v09995/543120/534210 v10192/543120/534210;v09890/543120/534210 v10124/453210/543201;\
      v09841/543120/534210 v10098/543120/534210"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v10956 v11065;v10939 v11033;v10967 v11058;v10962 v11071;v10949 v11040;v07594 v07841;v0\
    7616 v07854;v07601 v07848;v07570 v07828;v10373 v10705;v10387 v10670;v10392 v10691;v10380 v1071\
    2;v10359 v10642;v10399 v10719;v10406 v10698;v10380 v10712;v10392 v10677;v10366 v10649;v11243 v\
    11468;v11156 v11381;v11189 v11414;v11250 v11475;v11163 v11388;v11108 v11333"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v10956/021534/021453 v11065/354201/453021;v10939/021543/021543 v11033/354210/543021;v1\
    0967/021543/021543 v11058/354210/543021;v10962/021534/021453 v11071/354201/453021;v10949/12054\
    3/201543 v11040/453210/543201;v07594/425013/341502 v07841/435102/435102;v07616/425013/341502 v\
    07854/435102/435102;v07601/425013/341502 v07848/435102/435102;v07570/425013/341502 v07828/4351\
    02/435102;v10373/345102/435012 v10705/354201/453021;v10387/345102/435012 v10670/354201/453021;\
    v10392/345102/435012 v10691/354201/453021;v10380/345102/435012 v10712/354201/453021;v10359/345\
    102/435012 v10642/354201/453021;v10399/543102/435210 v10719/453201/453201;v10406/543102/43521\
    0 v10698/453201/453201;v10380/543102/435210 v10712/453201/453201;v10392/453201/453201 v10677/4\
    53201/453201;v10366/543102/435210 v10649/453201/453201;v11243/354210/543021 v11468/354210/5430\
    21;v11156/354210/543021 v11381/354210/543021;v11189/354210/543021 v11414/354210/543021;v11250/\
    354210/543021 v11475/354210/543021;v11163/453210/543201 v11388/453210/543201;v11108/354210/543\
    021 v11333/354210/543021"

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
    ";;;;;;;;;v10933 v11015;v10949 v11026;v10949 v11040;v10946 v11021;v07607 v07801;v07616 v07815;v\
    07612 v07808;v07581 v07794;v10293 v10516;v10293 v10502;v10300 v10509;v10300 v10523;v10288 v104\
    95;v10347 v10572;v10333 v10558;v10340 v10565;v10326 v10551;v10319 v10544;v11216 v11441;v11135 \
    v11360;v11176 v11401;v11223 v11448;v11142 v11367;v11095 v11320"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v10933/021534/021453 v11015/354201/453021;v10949/354201/453021 v11026/354201/453\
      021;v10949/021534/021453 v11040/354201/453021;v10946/021534/021453 v11021/354201/453021;\
      v07607/435102/435102 v07801/435102/435102;v07616/435102/435102 v07815/435102/435102;v076\
      12/435102/435102 v07808/435102/435102;v07581/425013/341502 v07794/435102/435102;v10293/3\
      45102/435012 v10516/354201/453021;v10293/354201/453021 v10502/354201/453021;v10300/35420\
      1/453021 v10509/354201/453021;v10300/345102/435012 v10523/354201/453021;v10288/345102/43\
      5012 v10495/354201/453021;v10347/453201/453201 v10572/453201/453201;v10333/453201/45320\
      1 v10558/453201/453201;v10340/453201/453201 v10565/453201/453201;v10326/453201/453201 v1\
      0551/453201/453201;v10319/453201/453201 v10544/453201/453201;v11216/354210/543021 v11441\
      /354210/543021;v11135/354210/543021 v11360/354210/543021;v11176/354210/543021 v11401/354\
      210/543021;v11223/354210/543021 v11448/354210/543021;v11142/453210/543201 v11367/453210/\
      543201;v11095/354210/543021 v11320/354210/543021"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v10962 v11053;v10967 v11058;v10949 v11026;v07581 v07768;v07588 v07775;v07581 v07768;\
    v07577 v07762;v10326 v10607;v10340 v10593;v10347 v10600;v10333 v10614;v10319 v10586;v10333 v10\
    614;v10347 v10600;v10326 v10607;v10340 v10593;v10319 v10586;v11236 v11461;v11149 v11374;v1118\
    3 v11408;v11236 v11461;v11149 v11374;v11102 v11327"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v10962/354201/453021 v11053/354201/453021;v10967/120534/201453 v11058/453201/453201;\
    v10949/453210/543201 v11026/453210/543201;v07581/435102/435102 v07768/435102/435102;v07588/435\
    102/435102 v07775/435102/435102;v07581/534102/435120 v07768/534102/435120;v07577/435102/43510\
    2 v07762/435102/435102;v10326/345102/435012 v10607/354201/453021;v10340/345102/435012 v10593/3\
    54201/453021;v10347/345102/435012 v10600/354201/453021;v10333/345102/435012 v10614/354201/4530\
    21;v10319/345102/435012 v10586/354201/453021;v10333/543102/435210 v10614/453201/453201;v10347/\
    543102/435210 v10600/453201/453201;v10326/543102/435210 v10607/453201/453201;v10340/543102/435\
    210 v10593/453201/453201;v10319/543102/435210 v10586/453201/453201;v11236/354210/543021 v11461\
    /354210/543021;v11149/354210/543021 v11374/354210/543021;v11183/354210/543021 v11408/354210/54\
    3021;v11236/453210/543201 v11461/453210/543201;v11149/453210/543201 v11374/453210/543201;v1110\
    2/354210/543021 v11327/354210/543021"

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
    ";;;;;;;;;;;v10956 v11065;v10939 v11033;v07601 v07848;v07616 v07854;v07594 v07841;v07570 v\
      07828;v10380 v10712;v10392 v10677;v10406 v10698;v10399 v10719;v10366 v10649;v10380 v1071\
      2;v10392 v10691;v10373 v10705;v10387 v10670;v10359 v10642;v11250 v11475;v11163 v11388;v1\
      1189 v11414;v11243 v11468;v11156 v11381;v11108 v11333"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v10956/120534/201453 v11065/453201/453201;v10939/120543/201543 v11033/453210/5\
      43201;v07601/425013/341502 v07848/435102/435102;v07616/524013/341520 v07854/534102/43512\
      0;v07594/524013/341520 v07841/534102/435120;v07570/524013/341520 v07828/534102/435120;v1\
      0380/345102/435012 v10712/354201/453021;v10392/354201/453021 v10677/354201/453021;v10406\
      /345102/435012 v10698/354201/453021;v10399/345102/435012 v10719/354201/453021;v10366/345\
      102/435012 v10649/354201/453021;v10380/543102/435210 v10712/453201/453201;v10392/543102/\
      435210 v10691/453201/453201;v10373/543102/435210 v10705/453201/453201;v10387/543102/4352\
      10 v10670/453201/453201;v10359/543102/435210 v10642/453201/453201;v11250/354210/543021 v\
      11475/354210/543021;v11163/354210/543021 v11388/354210/543021;v11189/453210/543201 v1141\
      4/453210/543201;v11243/453210/543201 v11468/453210/543201;v11156/453210/543201 v11381/45\
      3210/543201;v11108/453210/543201 v11333/453210/543201"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock272.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v10933 v11015;v07612 v07808;v07616 v07815;v07607 v07801;v07581 v07794;v10340 v1056\
    5;v10326 v10551;v10333 v10558;v10347 v10572;v10319 v10544;v10300 v10523;v10300 v10509;v10293 v\
    10516;v10293 v10502;v10288 v10495;v11223 v11448;v11142 v11367;v11176 v11401;v11216 v11441;v111\
    35 v11360;v11095 v11320"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v10933/120534/201453 v11015/453201/453201;v07612/534102/435120 v07808/534102/43512\
    0;v07616/534102/435120 v07815/534102/435120;v07607/534102/435120 v07801/534102/435120;v07581/5\
    24013/341520 v07794/534102/435120;v10340/354201/453021 v10565/354201/453021;v10326/354201/4530\
    21 v10551/354201/453021;v10333/354201/453021 v10558/354201/453021;v10347/354201/453021 v10572/\
    354201/453021;v10319/354201/453021 v10544/354201/453021;v10300/543102/435210 v10523/453201/453\
    201;v10300/453201/453201 v10509/453201/453201;v10293/543102/435210 v10516/453201/453201;v10293\
    /453201/453201 v10502/453201/453201;v10288/543102/435210 v10495/453201/453201;v11223/453210/54\
    3201 v11448/453210/543201;v11142/354210/543021 v11367/354210/543021;v11176/453210/543201 v1140\
    1/453210/543201;v11216/453210/543201 v11441/453210/543201;v11135/453210/543201 v11360/453210/5\
    43201;v11095/453210/543201 v11320/453210/543201"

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
    ";;;;;;;;;;;;;v04098 v04596;v04109 v04613;v04104 v04602;v04079 v04571;v05581 v06508;v05602 v065\
    36;v05595 v06529;v05588 v06515;v05504 v06417;v05616 v06550;v05623 v06564;v05588 v06515;v05630 \
    v06571;v05511 v06424;v07678 v08041;v07691 v08001;v07665 v07968;v07685 v08048;v07696 v08008;v07\
    637 v07898"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v04098/415023/314502 v04596/435012/345102;v04109/415032/315402 v04613/435021/3541\
    02;v04104/415023/314502 v04602/435012/345102;v04079/415032/315402 v04571/435021/354102;v05581/\
    425031/351402 v06508/435021/354102;v05602/425031/351402 v06536/435021/354102;v05595/425031/351\
    402 v06529/435021/354102;v05588/425031/351402 v06515/435021/354102;v05504/425031/351402 v06417\
    /435021/354102;v05616/524031/351420 v06550/534021/354120;v05623/524031/351420 v06564/534021/35\
    4120;v05588/524031/351420 v06515/534021/354120;v05630/524031/351420 v06571/534021/354120;v0551\
    1/524031/351420 v06424/534021/354120;v07678/425031/351402 v08041/435120/534102;v07691/425031/3\
    51402 v08001/435120/534102;v07665/435120/534102 v07968/435120/534102;v07685/425031/351402 v080\
    48/435120/534102;v07696/425031/351402 v08008/534120/534120;v07637/425031/351402 v07898/435120/\
    534102"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v04122 v04637;v04109 v04613;v04092 v04590;v05609 v06543;v05672 v06641;v05658 v06\
    627;v05637 v06578;v05532 v06452;v05637 v06578;v05658 v06627;v05609 v06543;v05672 v06641;v0553\
    2 v06452;v07700 v08054;v07700 v08015;v07672 v07975;v07700 v08054;v07700 v08015;v07644 v07905"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v04122/415023/314502 v04637/435012/345102;v04109/514023/314520 v04613/534012/345\
    120;v04092/415032/315402 v04590/435021/354102;v05609/425031/351402 v06543/435021/354102;v05672\
    /425031/351402 v06641/435021/354102;v05658/425031/351402 v06627/435021/354102;v05637/425031/35\
    1402 v06578/435021/354102;v05532/425031/351402 v06452/435021/354102;v05637/524031/351420 v0657\
    8/534021/354120;v05658/524031/351420 v06627/534021/354120;v05609/524031/351420 v06543/534021/3\
    54120;v05672/524031/351420 v06641/534021/354120;v05532/524031/351420 v06452/534021/354120;v077\
    00/425031/351402 v08054/435120/534102;v07700/435120/534102 v08015/435120/534102;v07672/435120/\
    534102 v07975/435120/534102;v07700/524031/351420 v08054/534120/534120;v07700/534120/534120 v08\
    015/534120/534120;v07644/425031/351402 v07905/435120/534102"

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
    ";;;;;;;;;;;;;;;v04098 v04596;v04079 v04571;v05588 v06515;v05630 v06571;v05623 v06564;v05616 v0\
    6550;v05511 v06424;v05588 v06515;v05595 v06529;v05581 v06508;v05602 v06536;v05504 v06417;v0768\
    5 v08048;v07696 v08008;v07665 v07968;v07678 v08041;v07691 v08001;v07637 v07898"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v04098/514023/314520 v04596/534012/345120;v04079/514032/315420 v04571/534021/35\
    4120;v05588/425031/351402 v06515/435021/354102;v05630/425031/351402 v06571/435021/354102;v0562\
    3/425031/351402 v06564/435021/354102;v05616/425031/351402 v06550/435021/354102;v05511/425031/3\
    51402 v06424/435021/354102;v05588/524031/351420 v06515/534021/354120;v05595/524031/351420 v065\
    29/534021/354120;v05581/524031/351420 v06508/534021/354120;v05602/524031/351420 v06536/534021/\
    354120;v05504/524031/351420 v06417/534021/354120;v07685/425031/351402 v08048/435120/534102;v07\
    696/524031/351420 v08008/435120/534102;v07665/534120/534120 v07968/534120/534120;v07678/524031\
    /351420 v08041/534120/534120;v07691/524031/351420 v08001/534120/534120;v07637/524031/351420 v0\
    7898/534120/534120"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v04074 v04566;v05546 v06466;v05567 v06494;v05560 v06487;v05553 v06473;v05497 v\
    06410;v05553 v06473;v05560 v06487;v05546 v06466;v05567 v06494;v05497 v06410;v07654 v08028;v076\
    65 v07994;v07661 v07962;v07654 v08028;v07665 v07994;v07631 v07892"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v04074/415023/314502 v04566/435012/345102;v05546/425031/351402 v06466/435021/3\
    54102;v05567/425031/351402 v06494/435021/354102;v05560/425031/351402 v06487/435021/354102;v055\
    53/425031/351402 v06473/435021/354102;v05497/425031/351402 v06410/435021/354102;v05553/524031/\
    351420 v06473/534021/354120;v05560/524031/351420 v06487/534021/354120;v05546/524031/351420 v06\
    466/534021/354120;v05567/524031/351420 v06494/534021/354120;v05497/524031/351420 v06410/534021\
    /354120;v07654/425031/351402 v08028/435120/534102;v07665/425031/351402 v07994/435120/534102;v0\
    7661/425031/351402 v07962/435120/534102;v07654/524031/351420 v08028/534120/534120;v07665/52403\
    1/351420 v07994/534120/534120;v07631/425031/351402 v07892/435120/534102"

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
    ";;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08411 v08995;v08398 v08976;v08350 v08921;v09666 \
    v10247;v09678 v10259;v09673 v10254;v09685 v10264;v09624 v10226;v10656 v10891;v10502 v10811;v10\
    551 v10844;v10663 v10898;v10593 v10858;v10446 v10766"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08392/345012/345012 v08970/345012/345012;v08404/345021/354012 v08988/345021/\
    354012;v08411/345021/354012 v08995/345021/354012;v08398/345012/345012 v08976/345012/345012;v08\
    350/345021/354012 v08921/345021/354012;v09666/435021/354102 v10247/435021/354102;v09678/435021\
    /354102 v10259/435021/354102;v09673/534012/345120 v10254/534012/345120;v09685/435021/354102 v1\
    0264/435021/354102;v09624/435021/354102 v10226/435021/354102;v10656/345120/534012 v10891/34512\
    0/534012;v10502/345120/534012 v10811/345120/534012;v10551/345120/534012 v10844/345120/534012;v\
    10663/345120/534012 v10898/345120/534012;v10593/345120/534012 v10858/354210/543021;v10446/3451\
    20/534012 v10766/345120/534012"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08452 v09062;v08458 v09068;v08424 v09014;v08378 v08956;v09699 v10271;v0972\
    5 v10264;v09685 v10264;v09739 v10259;v09659 v10240;v10670 v10905;v10516 v10811;v10565 v10858;v\
    10691 v10910;v10607 v10844;v10460 v10780"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08452/345012/345012 v09062/345012/345012;v08458/345012/345012 v09068/345012\
    /345012;v08424/345012/345012 v09014/345012/345012;v08378/345021/354012 v08956/345021/354012;v0\
    9699/435021/354102 v10271/435021/354102;v09725/435021/354102 v10264/453201/453201;v09685/53401\
    2/345120 v10264/534012/345120;v09739/534012/345120 v10259/354210/543021;v09659/435021/354102 v\
    10240/345120/534012;v10670/345120/534012 v10905/345120/534012;v10516/345120/534012 v10811/3542\
    10/543021;v10565/345120/534012 v10858/345120/534012;v10691/345120/534012 v10910/354210/543021;\
    v10607/345120/534012 v10844/354210/543021;v10460/345120/534012 v10780/345120/534012"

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
    ";;;;;;;;;;;;;;;;;;;v08472 v09082;v08431 v09021;v08385 v08963;v09692 v10264;v09720 v10271;v0967\
    8 v10259;v09725 v10264;v09652 v10240;v10677 v10910;v10523 v10818;v10572 v10865;v10698 v10924;v\
    10614 v10851;v10467 v10787"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08472/345012/345012 v09082/345012/345012;v08431/345012/345012 v09021/\
      345012/345012;v08385/345021/354012 v08963/345021/354012;v09692/435021/354102 v10264/5431\
      02/435210;v09720/534012/345120 v10271/543102/435210;v09678/534012/345120 v10259/534012/3\
      45120;v09725/534012/345120 v10264/354210/543021;v09652/435021/354102 v10240/435021/35410\
      2;v10677/345120/534012 v10910/345120/534012;v10523/345120/534012 v10818/354210/543021;v1\
      0572/345120/534012 v10865/345120/534012;v10698/345120/534012 v10924/345120/534012;v10614\
      /345120/534012 v10851/354210/543021;v10467/345120/534012 v10787/345120/534012"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08418 v09002;v08357 v08928;v09673 v10254;v09692 v10264;v09666 v10247;v096\
    99 v10271;v09631 v10233;v10663 v10898;v10509 v10818;v10558 v10851;v10684 v10917;v10600 v10865;\
    v10453 v10773"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08418/345012/345012 v09002/345012/345012;v08357/345021/354012 v08928/3450\
    21/354012;v09673/534012/345120 v10254/534012/345120;v09692/534012/345120 v10264/345120/534012;\
    v09666/534012/345120 v10247/534012/345120;v09699/534012/345120 v10271/534012/345120;v09631/435\
    021/354102 v10233/435021/354102;v10663/345120/534012 v10898/345120/534012;v10509/345120/53401\
    2 v10818/345120/534012;v10558/345120/534012 v10851/345120/534012;v10684/345120/534012 v10917/3\
    45120/534012;v10600/345120/534012 v10865/354210/543021;v10453/345120/534012 v10773/345120/5340\
    12"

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
    ";;;;;;;;;;;;;;;;;;;;;v08344 v08915;v09631 v10233;v09652 v10240;v09624 v10226;v09659 v10240;v09\
    619 v10221;v10628 v10877;v10495 v10806;v10544 v10837;v10635 v10884;v10586 v10837;v10439 v10759"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08344/345012/345012 v08915/345012/345012;v09631/534012/345120 v1023\
      3/534012/345120;v09652/534012/345120 v10240/534012/345120;v09624/534012/345120 v10226/53\
      4012/345120;v09659/534012/345120 v10240/543102/435210;v09619/534012/345120 v10221/534012\
      /345120;v10628/345120/534012 v10877/345120/534012;v10495/345120/534012 v10806/345120/534\
      012;v10544/345120/534012 v10837/345120/534012;v10635/345120/534012 v10884/345120/534012;\
      v10586/345120/534012 v10837/354210/543021;v10439/345120/534012 v10759/345120/534012"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08431 v09021;v08398 v08976;v08424 v09014;v08357 v08928;v1\
    0684 v10917;v10600 v10865;v10558 v10851;v10663 v10898;v10509 v10818;v10453 v10773"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/543012/345210 v09002/543012/345210;v08431/543021/354210 v09021/54\
    3021/354210;v08398/543012/345210 v08976/543012/345210;v08424/543021/354210 v09014/543021/35421\
    0;v08357/543021/354210 v08928/543021/354210;v10684/543120/534210 v10917/543120/534210;v10600/5\
    43120/534210 v10865/453210/543201;v10558/543120/534210 v10851/543120/534210;v10663/543120/5342\
    10 v10898/543120/534210;v10509/543120/534210 v10818/543120/534210;v10453/543120/534210 v10773/\
    543120/534210"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08411 v08995;v08458 v09068;v08385 v08963;v10698 v10924;v\
    10614 v10851;v10572 v10865;v10677 v10910;v10523 v10818;v10467 v10787"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08472/543012/345210 v09082/543012/345210;v08411/543012/345210 v08995/5\
    43012/345210;v08458/543021/354210 v09068/543021/354210;v08385/543021/354210 v08963/543021/3542\
    10;v10698/543120/534210 v10924/543120/534210;v10614/543120/534210 v10851/453210/543201;v10572/\
    543120/534210 v10865/543120/534210;v10677/543120/534210 v10910/543120/534210;v10523/543120/534\
    210 v10818/453210/543201;v10467/543120/534210 v10787/543120/534210"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock272.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08350 v08921;v10663 v10898;v10593 v10858;\
    v10551 v10844;v10656 v10891;v10502 v10811;v10446 v10766"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392/543012/345210 v08970/543012/345210;v08404/543021/354210 v08988/\
    543021/354210;v08350/543021/354210 v08921/543021/354210;v10663/543120/534210 v10898/543120/534\
    210;v10593/543120/534210 v10858/453210/543201;v10551/543120/534210 v10844/543120/534210;v10656\
    /543120/534210 v10891/543120/534210;v10502/543120/534210 v10811/543120/534210;v10446/543120/53\
    4210 v10766/543120/534210"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v08378 v08956;v10691 v10910;v10607 v10844;v10565 v\
      10858;v10670 v10905;v10516 v10811;v10460 v10780"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08452/543012/345210 v09062/543012/345210;v08378/543021/354210 v08956\
    /543021/354210;v10691/543120/534210 v10910/453210/543201;v10607/543120/534210 v10844/453210/54\
    3201;v10565/543120/534210 v10858/543120/534210;v10670/543120/534210 v10905/543120/534210;v1051\
    6/543120/534210 v10811/453210/543201;v10460/543120/534210 v10780/543120/534210"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v10635 v10884;v10586 v10837;v10544 v10837;v10628 v1087\
    7;v10495 v10806;v10439 v10759"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08344/543012/345210 v08915/543012/345210;v10635/543120/534210 v1088\
    4/543120/534210;v10586/543120/534210 v10837/453210/543201;v10544/543120/534210 v10837/543120/5\
    34210;v10628/543120/534210 v10877/543120/534210;v10495/543120/534210 v10806/543120/534210;v104\
    39/543120/534210 v10759/543120/534210"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11588 v11743;v11601 v11756;v11570 v117\
    25;v11518 v11673"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/354201/453021 v11750/354201/453021;v11563/354210/543021 v117\
    18/354210/543021;v11588/354210/543021 v11743/354210/543021;v11601/354201/453021 v11756/354201/\
    453021;v11570/453210/543201 v11725/453210/543201;v11518/354210/543021 v11673/354210/543021"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11556 v11711;v11570 v11725;v11551 v11706;v11505 v11\
    660"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/354201/453021 v11700/354201/453021;v11556/354201/453021 v11\
    711/354201/453021;v11570/354201/453021 v11725/354201/453021;v11551/354201/453021 v11706/354201\
    /453021;v11505/354210/543021 v11660/354210/543021"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11588 v11743;v11556 v11711;v11512 v11667"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/354201/453021 v11738/354201/453021;v11588/453201/453201 v1\
    1743/453201/453201;v11556/453210/543201 v11711/453210/543201;v11512/354210/543021 v11667/35421\
    0/543021"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11518 v11673"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/453201/453201 v11750/453201/453201;v11563/453210/543201 v\
    11718/453210/543201;v11518/453210/543201 v11673/453210/543201"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/453201/453201 v11700/453201/453201;v11505/453210/543201 \
    v11660/453210/543201"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block272.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/354201/453021 v11655/354201/453021"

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

end EN.Certificate.ReplayGluingRows.Block272.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block272 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block272



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block272.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block272.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block272.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block272.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block272.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block272.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block272.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block272.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block272
end
end
