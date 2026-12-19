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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block157Matrix

/-! Check gluing witnesses and assemble the verified table for block 192. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock192.B0000 -/
section
/- ENReplay.Batches.GluingBlock192.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07011 v08538;v07017 v08556;v07031 v08544;v07024 v08563;v09492 v09600;v09496 v09607;v09504 v09\
    560;v09501 v09586;v09758 v10030;v09747 v09890;v09785 v10037;v09781 v09932;v09770 v09967;v0540\
    9 v06256;v05421 v06263;v05416 v06214;v05435 v06291;v08227 v08712;v08246 v08733;v08239 v08719;v\
    08234 v08663;v08260 v08740;v09534 v09706;v09541 v09713;v09553 v09692;v09513 v09638;v09548 v096\
    78;v09981 v10178;v09876 v10124;v09988 v10185;v09953 v10164;v09827 v10084;v09918 v10150"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07011/032145/032145 v08538/350412/245031;v07017/032154/032154 v08556/350421/254031;v07031/032\
    145/032145 v08544/350412/245031;v07024/032154/032154 v08563/350421/254031;v09492/024153/03152\
    4 v09600/342510/542013;v09496/540312/245310 v09607/432501/452103;v09504/105234/103452 v09560/3\
    42510/542013;v09501/123054/301254 v09586/342510/542013;v09758/024153/031524 v10030/342510/5420\
    13;v09747/024153/031524 v09890/342510/542013;v09785/024153/031524 v10037/342510/542013;v09781/\
    342510/542013 v09932/342510/542013;v09770/351420/524031 v09967/342510/542013;v05409/350124/234\
    051 v06256/450312/245301;v05421/350124/234051 v06263/450312/245301;v05416/450213/243501 v06214\
    /450312/245301;v05435/350124/234051 v06291/450312/245301;v08227/150243/203541 v08712/350421/25\
    4031;v08246/150243/203541 v08733/350421/254031;v08239/150243/203541 v08719/350421/254031;v0823\
    4/150243/203541 v08663/350421/254031;v08260/150243/203541 v08740/350421/254031;v09534/450321/2\
    54301 v09706/351420/524031;v09541/450321/254301 v09713/351420/524031;v09553/450321/254301 v096\
    92/342510/542013;v09513/450321/254301 v09638/351420/524031;v09548/450321/254301 v09678/351420/\
    524031;v09981/351420/524031 v10178/351420/524031;v09876/351420/524031 v10124/351420/524031;v09\
    988/351420/524031 v10185/351420/524031;v09953/351420/524031 v10164/342510/542013;v09827/351420\
    /524031 v10084/351420/524031;v09918/351420/524031 v10150/351420/524031"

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
    9 v06319;v05435 v06242;v05485 v06389;v08253 v08747;v08301 v08852;v08284 v08789;v08260 v08698;v\
    08320 v08873;v09567 v09720;v09593 v09725;v09586 v09678;v09527 v09652;v09560 v09692;v09995 v101\
    92;v09890 v10124;v10016 v10197;v09967 v10150;v09841 v10098;v09932 v10164"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07044/032145/032145 v08630/350412/245031;v07064/032145/032145 v08582/350412/245031;v07057/03\
    2145/032145 v08636/350412/245031;v09496/024153/031524 v09567/432501/452103;v09504/015243/01354\
    2 v09560/432501/452103;v09501/015243/013542 v09548/432501/452103;v09504/123054/301254 v09553/4\
    32501/452103;v09765/024153/031524 v09995/342510/542013;v09747/015243/013542 v09876/342510/5420\
    13;v09774/015243/013542 v10002/342510/542013;v09770/342510/542013 v09918/342510/542013;v09781/\
    351420/524031 v09953/342510/542013;v05442/350124/234051 v06284/450312/245301;v05459/450213/243\
    501 v06319/450312/245301;v05435/450213/243501 v06242/450312/245301;v05485/450213/243501 v06389\
    /450312/245301;v08253/150243/203541 v08747/350421/254031;v08301/150243/203541 v08852/350421/25\
    4031;v08284/150243/203541 v08789/350421/254031;v08260/350421/254031 v08698/350421/254031;v0832\
    0/150243/203541 v08873/350421/254031;v09567/450321/254301 v09720/351420/524031;v09593/450321/2\
    54301 v09725/342510/542013;v09586/351420/524031 v09678/342510/542013;v09527/351420/524031 v096\
    52/351420/524031;v09560/351420/524031 v09692/351420/524031;v09995/351420/524031 v10192/351420/\
    524031;v09890/351420/524031 v10124/342510/542013;v10016/351420/524031 v10197/342510/542013;v09\
    967/351420/524031 v10150/342510/542013;v09841/351420/524031 v10098/351420/524031;v09932/351420\
    /524031 v10164/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07091 v08570;v07084 v08589;v09496 v09607;v09492 v09600;v09496 v09567;v09504 v09593;v09785 v\
    10037;v09754 v09897;v09792 v10044;v09785 v09939;v09774 v09974;v05421 v06263;v05449 v06298;v054\
    21 v06221;v05459 v06326;v08239 v08719;v08279 v08775;v08274 v08761;v08239 v08670;v08284 v08782;\
    v09541 v09713;v09574 v09732;v09581 v09699;v09520 v09645;v09553 v09685;v09988 v10185;v09883 v10\
    131;v10009 v10204;v09960 v10171;v09834 v10091;v09925 v10157"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07091/032145/032145 v08570/350412/245031;v07084/032154/032154 v08589/350421/254031;v09496/5\
    40312/245310 v09607/432501/452103;v09492/204135/130425 v09600/432501/452103;v09496/204135/1304\
    25 v09567/342510/542013;v09504/204135/130425 v09593/342510/542013;v09785/024153/031524 v10037/\
    342510/542013;v09754/351420/524031 v09897/342510/542013;v09792/351420/524031 v10044/342510/542\
    013;v09785/342510/542013 v09939/342510/542013;v09774/351420/524031 v09974/342510/542013;v05421\
    /350124/234051 v06263/450312/245301;v05449/450213/243501 v06298/450312/245301;v05421/450213/24\
    3501 v06221/450312/245301;v05459/350124/234051 v06326/450312/245301;v08239/150243/203541 v0871\
    9/350421/254031;v08279/150243/203541 v08775/350421/254031;v08274/150243/203541 v08761/350421/2\
    54031;v08239/350421/254031 v08670/350421/254031;v08284/350421/254031 v08782/350421/254031;v095\
    41/450321/254301 v09713/351420/524031;v09574/450321/254301 v09732/351420/524031;v09581/450321/\
    254301 v09699/342510/542013;v09520/450321/254301 v09645/351420/524031;v09553/351420/524031 v09\
    685/351420/524031;v09988/351420/524031 v10185/351420/524031;v09883/351420/524031 v10131/351420\
    /524031;v10009/351420/524031 v10204/351420/524031;v09960/351420/524031 v10171/342510/542013;v0\
    9834/351420/524031 v10091/351420/524031;v09925/351420/524031 v10157/351420/524031"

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
      9754 v09883;v09796 v10023;v09774 v09925;v09785 v09960;v05428 v06277;v05454 v06312;v0542\
      8 v06235;v05471 v06375;v08267 v08754;v08308 v08859;v08291 v08796;v08267 v08705;v08325 v0\
      8880;v09560 v09725;v09586 v09739;v09593 v09685;v09527 v09659;v09567 v09699;v10002 v10197\
      \x3bv09897 v10131;v10023 v10211;v09974 v10157;v09848 v10105;v09939 v10171"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07078/032145/032145 v08650/350412/245031;v09504/024153/031524 v09593/432501/452103;v09501/\
    213045/310245 v09586/432501/452103;v09504/213045/310245 v09553/342510/542013;v09496/213045/310\
    245 v09581/432501/452103;v09774/024153/031524 v10016/342510/542013;v09754/342510/542013 v09883\
    /342510/542013;v09796/351420/524031 v10023/342510/542013;v09774/342510/542013 v09925/342510/54\
    2013;v09785/351420/524031 v09960/342510/542013;v05428/350124/234051 v06277/450312/245301;v0545\
    4/450213/243501 v06312/450312/245301;v05428/450213/243501 v06235/450312/245301;v05471/350124/2\
    34051 v06375/450312/245301;v08267/150243/203541 v08754/350421/254031;v08308/150243/203541 v088\
    59/350421/254031;v08291/150243/203541 v08796/350421/254031;v08267/350421/254031 v08705/350421/\
    254031;v08325/350421/254031 v08880/350421/254031;v09560/450321/254301 v09725/351420/524031;v09\
    586/450321/254301 v09739/351420/524031;v09593/351420/524031 v09685/342510/542013;v09527/450321\
    /254301 v09659/351420/524031;v09567/351420/524031 v09699/351420/524031;v10002/351420/524031 v1\
    0197/351420/524031;v09897/351420/524031 v10131/342510/542013;v10023/351420/524031 v10211/35142\
    0/524031;v09974/351420/524031 v10157/342510/542013;v09848/351420/524031 v10105/351420/524031;v\
    09939/351420/524031 v10171/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07091 v08570;v07031 v08544;v07064 v08582;v07084 v08589;v09792 v10044;v09785 v09939;v0978\
    5 v10037;v09754 v09897;v09774 v09974;v05449 v06298;v05421 v06263;v05421 v06221;v05459 v06326;v\
    09574 v09732;v09581 v09699;v09541 v09713;v09520 v09645;v09553 v09685;v08274 v08761;v08239 v087\
    19;v08279 v08775;v08239 v08670;v08284 v08782;v10009 v10204;v09960 v10171;v09988 v10185;v09883 \
    v10131;v09834 v10091;v09925 v10157"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07091/302145/132045 v08570/530412/245130;v07031/302145/132045 v08544/530412/245130;v07064\
    /302154/132054 v08582/530421/254130;v07084/302154/132054 v08589/530421/254130;v09792/531420/52\
    4130 v10044/432510/542103;v09785/432510/542103 v09939/432510/542103;v09785/204153/130524 v1003\
    7/432510/542103;v09754/531420/524130 v09897/432510/542103;v09774/531420/524130 v09974/432510/5\
    42103;v05449/540213/243510 v06298/540312/245310;v05421/530124/234150 v06263/540312/245310;v054\
    21/540213/243510 v06221/540312/245310;v05459/530124/234150 v06326/540312/245310;v09574/540321/\
    254310 v09732/531420/524130;v09581/540321/254310 v09699/432510/542103;v09541/540321/254310 v09\
    713/531420/524130;v09520/540321/254310 v09645/531420/524130;v09553/531420/524130 v09685/531420\
    /524130;v08274/510243/213540 v08761/530421/254130;v08239/510243/213540 v08719/530421/254130;v0\
    8279/510243/213540 v08775/530421/254130;v08239/530421/254130 v08670/530421/254130;v08284/53042\
    1/254130 v08782/530421/254130;v10009/531420/524130 v10204/531420/524130;v09960/531420/524130 v\
    10171/432510/542103;v09988/531420/524130 v10185/531420/524130;v09883/531420/524130 v10131/5314\
    20/524130;v09834/531420/524130 v10091/531420/524130;v09925/531420/524130 v10157/531420/524130"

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
    7 v09890;v09770 v09967;v05421 v06263;v05409 v06256;v05416 v06214;v05435 v06291;v09541 v09713;v\
    09553 v09692;v09534 v09706;v09513 v09638;v09548 v09678;v08239 v08719;v08227 v08712;v08246 v087\
    33;v08234 v08663;v08260 v08740;v09988 v10185;v09953 v10164;v09981 v10178;v09876 v10124;v09827 \
    v10084;v09918 v10150"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07011/302145/132045 v08538/530412/245130;v07017/302154/132054 v08556/530421/254130;v0702\
    4/302154/132054 v08563/530421/254130;v09785/204153/130524 v10037/432510/542103;v09781/432510/5\
    42103 v09932/432510/542103;v09758/204153/130524 v10030/432510/542103;v09747/204153/130524 v098\
    90/432510/542103;v09770/531420/524130 v09967/432510/542103;v05421/530124/234150 v06263/540312/\
    245310;v05409/530124/234150 v06256/540312/245310;v05416/540213/243510 v06214/540312/245310;v05\
    435/530124/234150 v06291/540312/245310;v09541/540321/254310 v09713/531420/524130;v09553/540321\
    /254310 v09692/432510/542103;v09534/540321/254310 v09706/531420/524130;v09513/540321/254310 v0\
    9638/531420/524130;v09548/540321/254310 v09678/531420/524130;v08239/510243/213540 v08719/53042\
    1/254130;v08227/510243/213540 v08712/530421/254130;v08246/510243/213540 v08733/530421/254130;v\
    08234/510243/213540 v08663/530421/254130;v08260/510243/213540 v08740/530421/254130;v09988/5314\
    20/524130 v10185/531420/524130;v09953/531420/524130 v10164/432510/542103;v09981/531420/524130 \
    v10178/531420/524130;v09876/531420/524130 v10124/531420/524130;v09827/531420/524130 v10084/531\
    420/524130;v09918/531420/524130 v10150/531420/524130"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07044 v08630;v07057 v08636;v09774 v10002;v09770 v09918;v09765 v09995;v09747 v09876;v097\
    81 v09953;v05459 v06319;v05442 v06284;v05435 v06242;v05485 v06389;v09593 v09725;v09586 v09678;\
    v09567 v09720;v09527 v09652;v09560 v09692;v08284 v08789;v08253 v08747;v08301 v08852;v08260 v08\
    698;v08320 v08873;v10016 v10197;v09967 v10150;v09995 v10192;v09890 v10124;v09841 v10098;v0993\
    2 v10164"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07044/302145/132045 v08630/530412/245130;v07057/302145/132045 v08636/530412/245130;v097\
    74/105243/103542 v10002/432510/542103;v09770/432510/542103 v09918/432510/542103;v09765/204153/\
    130524 v09995/432510/542103;v09747/105243/103542 v09876/432510/542103;v09781/531420/524130 v09\
    953/432510/542103;v05459/540213/243510 v06319/540312/245310;v05442/530124/234150 v06284/540312\
    /245310;v05435/540213/243510 v06242/540312/245310;v05485/540213/243510 v06389/540312/245310;v0\
    9593/540321/254310 v09725/432510/542103;v09586/531420/524130 v09678/432510/542103;v09567/54032\
    1/254310 v09720/531420/524130;v09527/531420/524130 v09652/531420/524130;v09560/531420/524130 v\
    09692/531420/524130;v08284/510243/213540 v08789/530421/254130;v08253/510243/213540 v08747/5304\
    21/254130;v08301/510243/213540 v08852/530421/254130;v08260/530421/254130 v08698/530421/254130;\
    v08320/510243/213540 v08873/530421/254130;v10016/531420/524130 v10197/432510/542103;v09967/531\
    420/524130 v10150/432510/542103;v09995/531420/524130 v10192/531420/524130;v09890/531420/52413\
    0 v10124/432510/542103;v09841/531420/524130 v10098/531420/524130;v09932/531420/524130 v10164/5\
    31420/524130"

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
      0;v05454 v06312;v05428 v06277;v05428 v06235;v05471 v06375;v09586 v09739;v09593 v09685;v0\
      9560 v09725;v09527 v09659;v09567 v09699;v08291 v08796;v08267 v08754;v08308 v08859;v0826\
      7 v08705;v08325 v08880;v10023 v10211;v09974 v10157;v10002 v10197;v09897 v10131;v09848 v1\
      0105;v09939 v10171"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07078/302145/132045 v08650/530412/245130;v09796/531420/524130 v10023/432510/54210\
      3;v09774/432510/542103 v09925/432510/542103;v09774/204153/130524 v10016/432510/542103;v0\
      9754/432510/542103 v09883/432510/542103;v09785/531420/524130 v09960/432510/542103;v05454\
      /540213/243510 v06312/540312/245310;v05428/530124/234150 v06277/540312/245310;v05428/540\
      213/243510 v06235/540312/245310;v05471/530124/234150 v06375/540312/245310;v09586/540321/\
      254310 v09739/531420/524130;v09593/531420/524130 v09685/432510/542103;v09560/540321/2543\
      10 v09725/531420/524130;v09527/540321/254310 v09659/531420/524130;v09567/531420/524130 v\
      09699/531420/524130;v08291/510243/213540 v08796/530421/254130;v08267/510243/213540 v0875\
      4/530421/254130;v08308/510243/213540 v08859/530421/254130;v08267/530421/254130 v08705/53\
      0421/254130;v08325/530421/254130 v08880/530421/254130;v10023/531420/524130 v10211/531420\
      /524130;v09974/531420/524130 v10157/432510/542103;v10002/531420/524130 v10197/531420/524\
      130;v09897/531420/524130 v10131/432510/542103;v09848/531420/524130 v10105/531420/524130;\
      v09939/531420/524130 v10171/531420/524130"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10949 v11040;v10967 v11058;v07594 v07841;v0\
    7601 v07848;v07570 v07828;v07616 v07854;v10373 v10705;v10387 v10670;v10380 v10712;v10359 v1064\
    2;v10392 v10691;v10399 v10719;v10380 v10712;v10392 v10677;v10366 v10649;v10406 v10698;v11243 v\
    11468;v11156 v11381;v11250 v11475;v11163 v11388;v11108 v11333;v11189 v11414"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v10956/015234/013452 v11065/342501/452013;v10939/015243/013542 v11033/342510/542013;v1\
    0962/015234/013452 v11071/342501/452013;v10949/105243/103542 v11040/432510/542103;v10967/01524\
    3/013542 v11058/342510/542013;v07594/450213/243501 v07841/451302/425301;v07601/450213/243501 v\
    07848/451302/425301;v07570/450213/243501 v07828/451302/425301;v07616/450213/243501 v07854/4513\
    02/425301;v10373/351402/425031 v10705/342501/452013;v10387/351402/425031 v10670/342501/452013;\
    v10380/351402/425031 v10712/342501/452013;v10359/351402/425031 v10642/342501/452013;v10392/351\
    402/425031 v10691/342501/452013;v10399/531402/425130 v10719/432501/452103;v10380/531402/42513\
    0 v10712/432501/452103;v10392/432501/452103 v10677/432501/452103;v10366/531402/425130 v10649/4\
    32501/452103;v10406/531402/425130 v10698/432501/452103;v11243/342510/542013 v11468/342510/5420\
    13;v11156/342510/542013 v11381/342510/542013;v11250/342510/542013 v11475/342510/542013;v11163/\
    432510/542103 v11388/432510/542103;v11108/342510/542013 v11333/342510/542013;v11189/342510/542\
    013 v11414/342510/542013"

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
    07581 v07794;v07616 v07815;v10293 v10516;v10293 v10502;v10300 v10523;v10288 v10495;v10300 v105\
    09;v10347 v10572;v10340 v10565;v10326 v10551;v10319 v10544;v10333 v10558;v11216 v11441;v11135 \
    v11360;v11223 v11448;v11142 v11367;v11095 v11320;v11176 v11401"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v10933/015234/013452 v11015/342501/452013;v10949/015234/013452 v11040/342501/452\
      013;v10946/015234/013452 v11021/342501/452013;v10949/342501/452013 v11026/342501/452013;\
      v07607/451302/425301 v07801/451302/425301;v07612/451302/425301 v07808/451302/425301;v075\
      81/450213/243501 v07794/451302/425301;v07616/451302/425301 v07815/451302/425301;v10293/3\
      51402/425031 v10516/342501/452013;v10293/342501/452013 v10502/342501/452013;v10300/35140\
      2/425031 v10523/342501/452013;v10288/351402/425031 v10495/342501/452013;v10300/342501/45\
      2013 v10509/342501/452013;v10347/432501/452103 v10572/432501/452103;v10340/432501/45210\
      3 v10565/432501/452103;v10326/432501/452103 v10551/432501/452103;v10319/432501/452103 v1\
      0544/432501/452103;v10333/432501/452103 v10558/432501/452103;v11216/342510/542013 v11441\
      /342510/542013;v11135/342510/542013 v11360/342510/542013;v11223/342510/542013 v11448/342\
      510/542013;v11142/432510/542103 v11367/432510/542103;v11095/342510/542013 v11320/342510/\
      542013;v11176/342510/542013 v11401/342510/542013"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v10956 v11065;v10939 v11033;v10967 v11058;v07601 v07848;v07594 v07841;v07570 v07828;\
    v07616 v07854;v10380 v10712;v10392 v10677;v10399 v10719;v10366 v10649;v10406 v10698;v10380 v10\
    712;v10373 v10705;v10387 v10670;v10359 v10642;v10392 v10691;v11250 v11475;v11163 v11388;v1124\
    3 v11468;v11156 v11381;v11108 v11333;v11189 v11414"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v10956/105234/103452 v11065/432501/452103;v10939/105243/103542 v11033/432510/542103;\
    v10967/105243/103542 v11058/432510/542103;v07601/450213/243501 v07848/451302/425301;v07594/540\
    213/243510 v07841/541302/425310;v07570/540213/243510 v07828/541302/425310;v07616/540213/24351\
    0 v07854/541302/425310;v10380/351402/425031 v10712/342501/452013;v10392/342501/452013 v10677/3\
    42501/452013;v10399/351402/425031 v10719/342501/452013;v10366/351402/425031 v10649/342501/4520\
    13;v10406/351402/425031 v10698/342501/452013;v10380/531402/425130 v10712/432501/452103;v10373/\
    531402/425130 v10705/432501/452103;v10387/531402/425130 v10670/432501/452103;v10359/531402/425\
    130 v10642/432501/452103;v10392/531402/425130 v10691/432501/452103;v11250/342510/542013 v11475\
    /342510/542013;v11163/342510/542013 v11388/342510/542013;v11243/432510/542103 v11468/432510/54\
    2103;v11156/432510/542103 v11381/432510/542103;v11108/432510/542103 v11333/432510/542103;v1118\
    9/432510/542103 v11414/432510/542103"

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
    ";;;;;;;;;;;v10933 v11015;v10949 v11026;v07612 v07808;v07607 v07801;v07581 v07794;v07616 v\
      07815;v10340 v10565;v10326 v10551;v10347 v10572;v10319 v10544;v10333 v10558;v10300 v1052\
      3;v10293 v10516;v10293 v10502;v10288 v10495;v10300 v10509;v11223 v11448;v11142 v11367;v1\
      1216 v11441;v11135 v11360;v11095 v11320;v11176 v11401"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v10933/105234/103452 v11015/432501/452103;v10949/432501/452103 v11026/432501/4\
      52103;v07612/541302/425310 v07808/541302/425310;v07607/541302/425310 v07801/541302/42531\
      0;v07581/540213/243510 v07794/541302/425310;v07616/541302/425310 v07815/541302/425310;v1\
      0340/342501/452013 v10565/342501/452013;v10326/342501/452013 v10551/342501/452013;v10347\
      /342501/452013 v10572/342501/452013;v10319/342501/452013 v10544/342501/452013;v10333/342\
      501/452013 v10558/342501/452013;v10300/531402/425130 v10523/432501/452103;v10293/531402/\
      425130 v10516/432501/452103;v10293/432501/452103 v10502/432501/452103;v10288/531402/4251\
      30 v10495/432501/452103;v10300/432501/452103 v10509/432501/452103;v11223/432510/542103 v\
      11448/432510/542103;v11142/342510/542013 v11367/342510/542013;v11216/432510/542103 v1144\
      1/432510/542103;v11135/432510/542103 v11360/432510/542103;v11095/432510/542103 v11320/43\
      2510/542103;v11176/432510/542103 v11401/432510/542103"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock192.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v10962 v11053;v07581 v07768;v07581 v07768;v07577 v07762;v07588 v07775;v10326 v1060\
    7;v10340 v10593;v10333 v10614;v10319 v10586;v10347 v10600;v10333 v10614;v10326 v10607;v10340 v\
    10593;v10319 v10586;v10347 v10600;v11236 v11461;v11149 v11374;v11236 v11461;v11149 v11374;v111\
    02 v11327;v11183 v11408"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v10962/342501/452013 v11053/342501/452013;v07581/451302/425301 v07768/451302/42530\
    1;v07581/541302/425310 v07768/541302/425310;v07577/451302/425301 v07762/451302/425301;v07588/4\
    51302/425301 v07775/451302/425301;v10326/351402/425031 v10607/342501/452013;v10340/351402/4250\
    31 v10593/342501/452013;v10333/351402/425031 v10614/342501/452013;v10319/351402/425031 v10586/\
    342501/452013;v10347/351402/425031 v10600/342501/452013;v10333/531402/425130 v10614/432501/452\
    103;v10326/531402/425130 v10607/432501/452103;v10340/531402/425130 v10593/432501/452103;v10319\
    /531402/425130 v10586/432501/452103;v10347/531402/425130 v10600/432501/452103;v11236/342510/54\
    2013 v11461/342510/542013;v11149/342510/542013 v11374/342510/542013;v11236/432510/542103 v1146\
    1/432510/542103;v11149/432510/542103 v11374/432510/542103;v11102/342510/542013 v11327/342510/5\
    42013;v11183/342510/542013 v11408/342510/542013"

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
    ";;;;;;;;;;;;;v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05581 v06508;v05602 v065\
    36;v05588 v06515;v05504 v06417;v05595 v06529;v05616 v06550;v05588 v06515;v05630 v06571;v05511 \
    v06424;v05623 v06564;v07678 v08041;v07691 v08001;v07685 v08048;v07696 v08008;v07637 v07898;v07\
    665 v07968"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v04098/450123/234501 v04596/450312/245301;v04104/450123/234501 v04602/450312/2453\
    01;v04079/450132/235401 v04571/450321/254301;v04109/450132/235401 v04613/450321/254301;v05581/\
    450231/253401 v06508/450321/254301;v05602/450231/253401 v06536/450321/254301;v05588/450231/253\
    401 v06515/450321/254301;v05504/450231/253401 v06417/450321/254301;v05595/450231/253401 v06529\
    /450321/254301;v05616/540231/253410 v06550/540321/254310;v05588/540231/253410 v06515/540321/25\
    4310;v05630/540231/253410 v06571/540321/254310;v05511/540231/253410 v06424/540321/254310;v0562\
    3/540231/253410 v06564/540321/254310;v07678/450231/253401 v08041/451320/524301;v07691/450231/2\
    53401 v08001/451320/524301;v07685/450231/253401 v08048/451320/524301;v07696/450231/253401 v080\
    08/541320/524310;v07637/450231/253401 v07898/451320/524301;v07665/451320/524301 v07968/451320/\
    524301"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v04098 v04596;v04079 v04571;v04109 v04613;v05588 v06515;v05630 v06571;v05616 v06\
    550;v05511 v06424;v05623 v06564;v05588 v06515;v05581 v06508;v05602 v06536;v05504 v06417;v0559\
    5 v06529;v07685 v08048;v07696 v08008;v07678 v08041;v07691 v08001;v07637 v07898;v07665 v07968"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v04098/540123/234510 v04596/540312/245310;v04079/540132/235410 v04571/540321/254\
    310;v04109/540132/235410 v04613/540321/254310;v05588/450231/253401 v06515/450321/254301;v05630\
    /450231/253401 v06571/450321/254301;v05616/450231/253401 v06550/450321/254301;v05511/450231/25\
    3401 v06424/450321/254301;v05623/450231/253401 v06564/450321/254301;v05588/540231/253410 v0651\
    5/540321/254310;v05581/540231/253410 v06508/540321/254310;v05602/540231/253410 v06536/540321/2\
    54310;v05504/540231/253410 v06417/540321/254310;v05595/540231/253410 v06529/540321/254310;v076\
    85/450231/253401 v08048/451320/524301;v07696/540231/253410 v08008/451320/524301;v07678/540231/\
    253410 v08041/541320/524310;v07691/540231/253410 v08001/541320/524310;v07637/540231/253410 v07\
    898/541320/524310;v07665/541320/524310 v07968/541320/524310"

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
    ";;;;;;;;;;;;;;;v04074 v04566;v04092 v04590;v05546 v06466;v05567 v06494;v05553 v06473;v05497 v0\
    6410;v05560 v06487;v05553 v06473;v05546 v06466;v05567 v06494;v05497 v06410;v05560 v06487;v0765\
    4 v08028;v07665 v07994;v07654 v08028;v07665 v07994;v07631 v07892;v07661 v07962"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v04074/450123/234501 v04566/450312/245301;v04092/450123/234501 v04590/450312/24\
    5301;v05546/450231/253401 v06466/450321/254301;v05567/450231/253401 v06494/450321/254301;v0555\
    3/450231/253401 v06473/450321/254301;v05497/450231/253401 v06410/450321/254301;v05560/450231/2\
    53401 v06487/450321/254301;v05553/540231/253410 v06473/540321/254310;v05546/540231/253410 v064\
    66/540321/254310;v05567/540231/253410 v06494/540321/254310;v05497/540231/253410 v06410/540321/\
    254310;v05560/540231/253410 v06487/540321/254310;v07654/450231/253401 v08028/451320/524301;v07\
    665/450231/253401 v07994/451320/524301;v07654/540231/253410 v08028/541320/524310;v07665/540231\
    /253410 v07994/541320/524310;v07631/450231/253401 v07892/451320/524301;v07661/450231/253401 v0\
    7962/451320/524301"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v04122 v04637;v05609 v06543;v05672 v06641;v05637 v06578;v05532 v06452;v05658 v\
    06627;v05637 v06578;v05609 v06543;v05672 v06641;v05532 v06452;v05658 v06627;v07700 v08054;v077\
    00 v08015;v07700 v08054;v07700 v08015;v07644 v07905;v07672 v07975"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v04122/450123/234501 v04637/450312/245301;v05609/450231/253401 v06543/450321/2\
    54301;v05672/450231/253401 v06641/450321/254301;v05637/450231/253401 v06578/450321/254301;v055\
    32/450231/253401 v06452/450321/254301;v05658/450231/253401 v06627/450321/254301;v05637/540231/\
    253410 v06578/540321/254310;v05609/540231/253410 v06543/540321/254310;v05672/540231/253410 v06\
    641/540321/254310;v05532/540231/253410 v06452/540321/254310;v05658/540231/253410 v06627/540321\
    /254310;v07700/450231/253401 v08054/451320/524301;v07700/451320/524301 v08015/451320/524301;v0\
    7700/540231/253410 v08054/541320/524310;v07700/541320/524310 v08015/541320/524310;v07644/45023\
    1/253401 v07905/451320/524301;v07672/451320/524301 v07975/451320/524301"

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
    ";;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08350 v08921;v08411 v08995;v09666 \
    v10247;v09673 v10254;v09685 v10264;v09624 v10226;v09678 v10259;v10656 v10891;v10502 v10811;v10\
    663 v10898;v10593 v10858;v10446 v10766;v10551 v10844"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08392/350412/245031 v08970/350412/245031;v08404/350421/254031 v08988/350421/\
    254031;v08398/350412/245031 v08976/350412/245031;v08350/350421/254031 v08921/350421/254031;v08\
    411/350421/254031 v08995/350421/254031;v09666/450321/254301 v10247/450321/254301;v09673/540312\
    /245310 v10254/540312/245310;v09685/450321/254301 v10264/450321/254301;v09624/450321/254301 v1\
    0226/450321/254301;v09678/450321/254301 v10259/450321/254301;v10656/351420/524031 v10891/35142\
    0/524031;v10502/351420/524031 v10811/351420/524031;v10663/351420/524031 v10898/351420/524031;v\
    10593/351420/524031 v10858/342510/542013;v10446/351420/524031 v10766/351420/524031;v10551/3514\
    20/524031 v10844/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08452 v09062;v08424 v09014;v08378 v08956;v08458 v09068;v09699 v10271;v0968\
    5 v10264;v09739 v10259;v09659 v10240;v09725 v10264;v10670 v10905;v10516 v10811;v10691 v10910;v\
    10607 v10844;v10460 v10780;v10565 v10858"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08452/350412/245031 v09062/350412/245031;v08424/350412/245031 v09014/350412\
    /245031;v08378/350421/254031 v08956/350421/254031;v08458/350412/245031 v09068/350412/245031;v0\
    9699/450321/254301 v10271/450321/254301;v09685/540312/245310 v10264/540312/245310;v09739/54031\
    2/245310 v10259/342510/542013;v09659/450321/254301 v10240/351420/524031;v09725/450321/254301 v\
    10264/432501/452103;v10670/351420/524031 v10905/351420/524031;v10516/351420/524031 v10811/3425\
    10/542013;v10691/351420/524031 v10910/342510/542013;v10607/351420/524031 v10844/342510/542013;\
    v10460/351420/524031 v10780/351420/524031;v10565/351420/524031 v10858/351420/524031"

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
    ";;;;;;;;;;;;;;;;;;;v08418 v09002;v08357 v08928;v08431 v09021;v09673 v10254;v09666 v10247;v0969\
    9 v10271;v09631 v10233;v09692 v10264;v10663 v10898;v10509 v10818;v10684 v10917;v10600 v10865;v\
    10453 v10773;v10558 v10851"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08418/350412/245031 v09002/350412/245031;v08357/350421/254031 v08928/\
      350421/254031;v08431/350421/254031 v09021/350421/254031;v09673/540312/245310 v10254/5403\
      12/245310;v09666/540312/245310 v10247/540312/245310;v09699/540312/245310 v10271/540312/2\
      45310;v09631/450321/254301 v10233/450321/254301;v09692/540312/245310 v10264/351420/52403\
      1;v10663/351420/524031 v10898/351420/524031;v10509/351420/524031 v10818/351420/524031;v1\
      0684/351420/524031 v10917/351420/524031;v10600/351420/524031 v10865/342510/542013;v10453\
      /351420/524031 v10773/351420/524031;v10558/351420/524031 v10851/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08344 v08915;v08385 v08963;v09631 v10233;v09624 v10226;v09659 v10240;v096\
    19 v10221;v09652 v10240;v10628 v10877;v10495 v10806;v10635 v10884;v10586 v10837;v10439 v10759;\
    v10544 v10837"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08344/350412/245031 v08915/350412/245031;v08385/350412/245031 v08963/3504\
    12/245031;v09631/540312/245310 v10233/540312/245310;v09624/540312/245310 v10226/540312/245310;\
    v09659/540312/245310 v10240/531402/425130;v09619/540312/245310 v10221/540312/245310;v09652/540\
    312/245310 v10240/540312/245310;v10628/351420/524031 v10877/351420/524031;v10495/351420/52403\
    1 v10806/351420/524031;v10635/351420/524031 v10884/351420/524031;v10586/351420/524031 v10837/3\
    42510/542013;v10439/351420/524031 v10759/351420/524031;v10544/351420/524031 v10837/351420/5240\
    31"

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
    ";;;;;;;;;;;;;;;;;;;;;v08472 v09082;v09692 v10264;v09678 v10259;v09725 v10264;v09652 v10240;v09\
    720 v10271;v10677 v10910;v10523 v10818;v10698 v10924;v10614 v10851;v10467 v10787;v10572 v10865"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08472/350412/245031 v09082/350412/245031;v09692/450321/254301 v1026\
      4/531402/425130;v09678/540312/245310 v10259/540312/245310;v09725/540312/245310 v10264/34\
      2510/542013;v09652/450321/254301 v10240/450321/254301;v09720/540312/245310 v10271/531402\
      /425130;v10677/351420/524031 v10910/351420/524031;v10523/351420/524031 v10818/342510/542\
      013;v10698/351420/524031 v10924/351420/524031;v10614/351420/524031 v10851/342510/542013;\
      v10467/351420/524031 v10787/351420/524031;v10572/351420/524031 v10865/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08424 v09014;v08357 v08928;v08431 v09021;v1\
    0684 v10917;v10600 v10865;v10663 v10898;v10509 v10818;v10453 v10773;v10558 v10851"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08418/530412/245130 v09002/530412/245130;v08398/530412/245130 v08976/53\
    0412/245130;v08424/530421/254130 v09014/530421/254130;v08357/530421/254130 v08928/530421/25413\
    0;v08431/530421/254130 v09021/530421/254130;v10684/531420/524130 v10917/531420/524130;v10600/5\
    31420/524130 v10865/432510/542103;v10663/531420/524130 v10898/531420/524130;v10509/531420/5241\
    30 v10818/531420/524130;v10453/531420/524130 v10773/531420/524130;v10558/531420/524130 v10851/\
    531420/524130"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08404 v08988;v08350 v08921;v08411 v08995;v10663 v10898;v\
    10593 v10858;v10656 v10891;v10502 v10811;v10446 v10766;v10551 v10844"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08392/530412/245130 v08970/530412/245130;v08404/530421/254130 v08988/5\
    30421/254130;v08350/530421/254130 v08921/530421/254130;v08411/530421/254130 v08995/530421/2541\
    30;v10663/531420/524130 v10898/531420/524130;v10593/531420/524130 v10858/432510/542103;v10656/\
    531420/524130 v10891/531420/524130;v10502/531420/524130 v10811/531420/524130;v10446/531420/524\
    130 v10766/531420/524130;v10551/531420/524130 v10844/531420/524130"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock192.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v08378 v08956;v08458 v09068;v10691 v10910;v10607 v10844;\
    v10670 v10905;v10516 v10811;v10460 v10780;v10565 v10858"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08452/530412/245130 v09062/530412/245130;v08378/530421/254130 v08956/\
    530421/254130;v08458/530412/245130 v09068/530412/245130;v10691/531420/524130 v10910/432510/542\
    103;v10607/531420/524130 v10844/432510/542103;v10670/531420/524130 v10905/531420/524130;v10516\
    /531420/524130 v10811/432510/542103;v10460/531420/524130 v10780/531420/524130;v10565/531420/52\
    4130 v10858/531420/524130"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v08385 v08963;v10635 v10884;v10586 v10837;v10628 v\
      10877;v10495 v10806;v10439 v10759;v10544 v10837"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344/530412/245130 v08915/530412/245130;v08385/530412/245130 v08963\
    /530412/245130;v10635/531420/524130 v10884/531420/524130;v10586/531420/524130 v10837/432510/54\
    2103;v10628/531420/524130 v10877/531420/524130;v10495/531420/524130 v10806/531420/524130;v1043\
    9/531420/524130 v10759/531420/524130;v10544/531420/524130 v10837/531420/524130"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v10698 v10924;v10614 v10851;v10677 v10910;v10523 v1081\
    8;v10467 v10787;v10572 v10865"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08472/530412/245130 v09082/530412/245130;v10698/531420/524130 v1092\
    4/531420/524130;v10614/531420/524130 v10851/432510/542103;v10677/531420/524130 v10910/531420/5\
    24130;v10523/531420/524130 v10818/432510/542103;v10467/531420/524130 v10787/531420/524130;v105\
    72/531420/524130 v10865/531420/524130"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11570 v11725;v11518 v116\
    73;v11588 v11743"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/342501/452013 v11750/342501/452013;v11563/342510/542013 v117\
    18/342510/542013;v11601/342501/452013 v11756/342501/452013;v11570/432510/542103 v11725/432510/\
    542103;v11518/342510/542013 v11673/342510/542013;v11588/342510/542013 v11743/342510/542013"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11551 v11706;v11505 v11660;v11556 v11\
    711"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/342501/452013 v11700/342501/452013;v11570/342501/452013 v11\
    725/342501/452013;v11551/342501/452013 v11706/342501/452013;v11505/342510/542013 v11660/342510\
    /542013;v11556/342501/452013 v11711/342501/452013"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11518 v11673;v11588 v11743"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/432501/452103 v11750/432501/452103;v11563/432510/542103 v1\
    1718/432510/542103;v11518/432510/542103 v11673/432510/542103;v11588/432510/542103 v11743/43251\
    0/542103"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11505 v11660;v11556 v11711"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/432501/452103 v11700/432501/452103;v11505/432510/542103 v\
    11660/432510/542103;v11556/432501/452103 v11711/432501/452103"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11512 v11667"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/342501/452013 v11655/342501/452013;v11512/342501/452013 \
    v11667/342501/452013"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block192.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/342501/452013 v11738/342501/452013"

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

end EN.Certificate.ReplayGluingRows.Block192.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block192 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block192



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block192.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block192.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block192.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block192.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block192.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block192.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block192.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block192.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block192
end
end
