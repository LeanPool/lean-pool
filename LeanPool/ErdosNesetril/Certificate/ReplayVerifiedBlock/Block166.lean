/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block157Matrix

/-! Check gluing witnesses and assemble the verified table for block 166. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock166.B0001 -/
section
/- ENReplay.Batches.GluingBlock166.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08452 v09062;v09581 v09699;v09553 v09692;v09593 v09685;v09586 v09678;v09699 v1027\
    1;v09685 v10264;v09659 v10240;v09725 v10264;v09739 v10259;v10387 v10670;v10392 v10677;v10340 v\
    10593;v10293 v10502;v10326 v10551;v10670 v10905;v10691 v10910;v10460 v10780;v10565 v10858;v105\
    16 v10811;v10607 v10844"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08452/043512/045213 v09062/043512/045213;v09581/035412/045132 v09699/254301/45032\
    1;v09553/035412/045132 v09692/254301/450321;v09593/145302/405312 v09685/254301/450321;v09586/1\
    45302/405312 v09678/254301/450321;v09699/034521/054123 v10271/034521/054123;v09685/035412/0451\
    32 v10264/035412/045132;v09659/034521/054123 v10240/143520/504213;v09725/034521/054123 v10264/\
    254301/450321;v09739/035412/045132 v10259/253410/540231;v10387/143520/504213 v10670/253410/540\
    231;v10392/253410/540231 v10677/253410/540231;v10340/143520/504213 v10593/253410/540231;v10293\
    /253410/540231 v10502/253410/540231;v10326/253410/540231 v10551/253410/540231;v10670/143520/50\
    4213 v10905/143520/504213;v10691/143520/504213 v10910/253410/540231;v10460/143520/504213 v1078\
    0/143520/504213;v10565/143520/504213 v10858/143520/504213;v10516/143520/504213 v10811/253410/5\
    40231;v10607/143520/504213 v10844/253410/540231"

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
    ";;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07084 v08589;v07064 v08582;v08274 v08761;v08239 v087\
    19;v08239 v08670;v08284 v08782;v08279 v08775;v09792 v10044;v09785 v10037;v09774 v09974;v09785 \
    v09939;v09754 v09897;v10009 v10204;v09988 v10185;v09834 v10091;v09925 v10157;v09960 v10171;v09\
    883 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/213045/310245 v08570/045312/045312;v07031/213045/310245 v08544/045312/0453\
    12;v07084/213054/310254 v08589/045321/054312;v07064/213054/310254 v08582/045321/054312;v08274/\
    025143/031542 v08761/045321/054312;v08239/025143/031542 v08719/045321/054312;v08239/045321/054\
    312 v08670/045321/054312;v08284/045321/054312 v08782/045321/054312;v08279/025143/031542 v08775\
    /045321/054312;v09792/145320/504312 v10044/254310/540321;v09785/412053/312504 v10037/254310/54\
    0321;v09774/145320/504312 v09974/254310/540321;v09785/254310/540321 v09939/254310/540321;v0975\
    4/145320/504312 v09897/254310/540321;v10009/145320/504312 v10204/145320/504312;v09988/145320/5\
    04312 v10185/145320/504312;v09834/145320/504312 v10091/145320/504312;v09925/145320/504312 v101\
    57/145320/504312;v09960/145320/504312 v10171/254310/540321;v09883/145320/504312 v10131/145320/\
    504312"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07011 v08538;v07024 v08563;v07017 v08556;v08239 v08719;v08227 v08712;v08234 v08\
    663;v08260 v08740;v08246 v08733;v09785 v10037;v09758 v10030;v09770 v09967;v09781 v09932;v0974\
    7 v09890;v09988 v10185;v09981 v10178;v09827 v10084;v09918 v10150;v09953 v10164;v09876 v10124"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07011/213045/310245 v08538/045312/045312;v07024/213054/310254 v08563/045321/054\
    312;v07017/213054/310254 v08556/045321/054312;v08239/025143/031542 v08719/045321/054312;v08227\
    /025143/031542 v08712/045321/054312;v08234/025143/031542 v08663/045321/054312;v08260/025143/03\
    1542 v08740/045321/054312;v08246/025143/031542 v08733/045321/054312;v09785/412053/312504 v1003\
    7/254310/540321;v09758/412053/312504 v10030/254310/540321;v09770/145320/504312 v09967/254310/5\
    40321;v09781/254310/540321 v09932/254310/540321;v09747/412053/312504 v09890/254310/540321;v099\
    88/145320/504312 v10185/145320/504312;v09981/145320/504312 v10178/145320/504312;v09827/145320/\
    504312 v10084/145320/504312;v09918/145320/504312 v10150/145320/504312;v09953/145320/504312 v10\
    164/254310/540321;v09876/145320/504312 v10124/145320/504312"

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
    ";;;;;;;;;;;;;;;v07078 v08650;v07057 v08636;v08291 v08796;v08267 v08754;v08267 v08705;v08325 v0\
    8880;v08308 v08859;v09796 v10023;v09774 v10016;v09785 v09960;v09774 v09925;v09754 v09883;v1002\
    3 v10211;v10002 v10197;v09848 v10105;v09939 v10171;v09974 v10157;v09897 v10131"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07078/213045/310245 v08650/045312/045312;v07057/213054/310254 v08636/045321/05\
    4312;v08291/025143/031542 v08796/045321/054312;v08267/025143/031542 v08754/045321/054312;v0826\
    7/045321/054312 v08705/045321/054312;v08325/045321/054312 v08880/045321/054312;v08308/025143/0\
    31542 v08859/045321/054312;v09796/145320/504312 v10023/254310/540321;v09774/412053/312504 v100\
    16/254310/540321;v09785/145320/504312 v09960/254310/540321;v09774/254310/540321 v09925/254310/\
    540321;v09754/254310/540321 v09883/254310/540321;v10023/145320/504312 v10211/145320/504312;v10\
    002/145320/504312 v10197/145320/504312;v09848/145320/504312 v10105/145320/504312;v09939/145320\
    /504312 v10171/145320/504312;v09974/145320/504312 v10157/254310/540321;v09897/145320/504312 v1\
    0131/254310/540321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v08284 v08789;v08253 v08747;v08260 v08698;v08320 v08873;v08301 v\
    08852;v09774 v10002;v09765 v09995;v09781 v09953;v09770 v09918;v09747 v09876;v10016 v10197;v099\
    95 v10192;v09841 v10098;v09932 v10164;v09967 v10150;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/213045/310245 v08630/045312/045312;v08284/025143/031542 v08789/045321/0\
    54312;v08253/025143/031542 v08747/045321/054312;v08260/045321/054312 v08698/045321/054312;v083\
    20/025143/031542 v08873/045321/054312;v08301/025143/031542 v08852/045321/054312;v09774/521043/\
    321540 v10002/254310/540321;v09765/412053/312504 v09995/254310/540321;v09781/145320/504312 v09\
    953/254310/540321;v09770/254310/540321 v09918/254310/540321;v09747/521043/321540 v09876/254310\
    /540321;v10016/145320/504312 v10197/254310/540321;v09995/145320/504312 v10192/145320/504312;v0\
    9841/145320/504312 v10098/145320/504312;v09932/145320/504312 v10164/145320/504312;v09967/14532\
    0/504312 v10150/254310/540321;v09890/145320/504312 v10124/254310/540321"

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
    ";;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08431 v09021;v08424 v09014;v10399 \
    v10719;v10380 v10712;v10333 v10614;v10347 v10572;v10300 v10523;v10684 v10917;v10663 v10898;v10\
    453 v10773;v10558 v10851;v10600 v10865;v10509 v10818"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08418/045312/045312 v09002/045312/045312;v08398/045312/045312 v08976/045312/\
    045312;v08357/045321/054312 v08928/045321/054312;v08431/045321/054312 v09021/045321/054312;v08\
    424/045321/054312 v09014/045321/054312;v10399/145320/504312 v10719/254310/540321;v10380/145320\
    /504312 v10712/254310/540321;v10333/145320/504312 v10614/254310/540321;v10347/254310/540321 v1\
    0572/254310/540321;v10300/145320/504312 v10523/254310/540321;v10684/145320/504312 v10917/14532\
    0/504312;v10663/145320/504312 v10898/145320/504312;v10453/145320/504312 v10773/145320/504312;v\
    10558/145320/504312 v10851/145320/504312;v10600/145320/504312 v10865/254310/540321;v10509/1453\
    20/504312 v10818/145320/504312"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08411 v08995;v08404 v08988;v10380 v10712;v1037\
    3 v10705;v10326 v10607;v10340 v10565;v10293 v10516;v10663 v10898;v10656 v10891;v10446 v10766;v\
    10551 v10844;v10593 v10858;v10502 v10811"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08392/045312/045312 v08970/045312/045312;v08350/045321/054312 v08921/045321\
    /054312;v08411/045321/054312 v08995/045321/054312;v08404/045321/054312 v08988/045321/054312;v1\
    0380/145320/504312 v10712/254310/540321;v10373/145320/504312 v10705/254310/540321;v10326/14532\
    0/504312 v10607/254310/540321;v10340/254310/540321 v10565/254310/540321;v10293/145320/504312 v\
    10516/254310/540321;v10663/145320/504312 v10898/145320/504312;v10656/145320/504312 v10891/1453\
    20/504312;v10446/145320/504312 v10766/145320/504312;v10551/145320/504312 v10844/145320/504312;\
    v10593/145320/504312 v10858/254310/540321;v10502/145320/504312 v10811/145320/504312"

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
    ";;;;;;;;;;;;;;;;;;;v08344 v08915;v08385 v08963;v08378 v08956;v10366 v10649;v10359 v10642;v1031\
    9 v10586;v10319 v10544;v10288 v10495;v10635 v10884;v10628 v10877;v10439 v10759;v10544 v10837;v\
    10586 v10837;v10495 v10806"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08344/045312/045312 v08915/045312/045312;v08385/045312/045312 v08963/\
      045312/045312;v08378/045312/045312 v08956/045312/045312;v10366/145320/504312 v10649/2543\
      10/540321;v10359/145320/504312 v10642/254310/540321;v10319/145320/504312 v10586/254310/5\
      40321;v10319/254310/540321 v10544/254310/540321;v10288/145320/504312 v10495/254310/54032\
      1;v10635/145320/504312 v10884/145320/504312;v10628/145320/504312 v10877/145320/504312;v1\
      0439/145320/504312 v10759/145320/504312;v10544/145320/504312 v10837/145320/504312;v10586\
      /145320/504312 v10837/254310/540321;v10495/145320/504312 v10806/145320/504312"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08472 v09082;v08458 v09068;v10406 v10698;v10392 v10691;v10347 v10600;v103\
    33 v10558;v10300 v10509;v10698 v10924;v10677 v10910;v10467 v10787;v10572 v10865;v10614 v10851;\
    v10523 v10818"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08472/045312/045312 v09082/045312/045312;v08458/045321/054312 v09068/0453\
    21/054312;v10406/145320/504312 v10698/254310/540321;v10392/145320/504312 v10691/254310/540321;\
    v10347/145320/504312 v10600/254310/540321;v10333/254310/540321 v10558/254310/540321;v10300/254\
    310/540321 v10509/254310/540321;v10698/145320/504312 v10924/145320/504312;v10677/145320/50431\
    2 v10910/145320/504312;v10467/145320/504312 v10787/145320/504312;v10572/145320/504312 v10865/1\
    45320/504312;v10614/145320/504312 v10851/254310/540321;v10523/145320/504312 v10818/254310/5403\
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
    ";;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10392 v10677;v10387 v10670;v10340 v10593;v10326 v10551;v10\
    293 v10502;v10691 v10910;v10670 v10905;v10460 v10780;v10565 v10858;v10607 v10844;v10516 v10811"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08452/045312/045312 v09062/045312/045312;v10392/254310/540321 v1067\
      7/254310/540321;v10387/145320/504312 v10670/254310/540321;v10340/145320/504312 v10593/25\
      4310/540321;v10326/254310/540321 v10551/254310/540321;v10293/254310/540321 v10502/254310\
      /540321;v10691/145320/504312 v10910/254310/540321;v10670/145320/504312 v10905/145320/504\
      312;v10460/145320/504312 v10780/145320/504312;v10565/145320/504312 v10858/145320/504312;\
      v10607/145320/504312 v10844/254310/540321;v10516/145320/504312 v10811/254310/540321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10962 v11071;v10967 v11058;v10939 v11033;v10949 v11040;v1\
    1243 v11468;v11250 v11475;v11108 v11333;v11189 v11414;v11156 v11381;v11163 v11388"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v10956/520134/231450 v11065/253401/450231;v10962/520134/231450 v11071/25\
    3401/450231;v10967/520143/231540 v11058/253410/540231;v10939/520143/231540 v11033/253410/54023\
    1;v10949/521043/321540 v11040/254310/540321;v11243/253410/540231 v11468/253410/540231;v11250/2\
    53410/540231 v11475/253410/540231;v11108/253410/540231 v11333/253410/540231;v11189/253410/5402\
    31 v11414/253410/540231;v11156/253410/540231 v11381/253410/540231;v11163/254310/540321 v11388/\
    254310/540321"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10967 v11058;v10949 v11040;v10939 v11033;v11250 v11475;v\
    11243 v11468;v11108 v11333;v11189 v11414;v11163 v11388;v11156 v11381"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v10956/521034/321450 v11065/254301/450321;v10967/521043/321540 v11058/2\
    54310/540321;v10949/520143/231540 v11040/253410/540231;v10939/521043/321540 v11033/254310/5403\
    21;v11250/253410/540231 v11475/253410/540231;v11243/254310/540321 v11468/254310/540321;v11108/\
    254310/540321 v11333/254310/540321;v11189/254310/540321 v11414/254310/540321;v11163/253410/540\
    231 v11388/253410/540231;v11156/254310/540321 v11381/254310/540321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock166.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10962 v11053;v10949 v11026;v10949 v11026;v11236 v11461;v11236 v11461;\
    v11102 v11327;v11183 v11408;v11149 v11374;v11149 v11374"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10962/253401/450231 v11053/253401/450231;v10949/253410/540231 v11026/\
    253410/540231;v10949/254310/540321 v11026/254310/540321;v11236/253410/540231 v11461/253410/540\
    231;v11236/254310/540321 v11461/254310/540321;v11102/253410/540231 v11327/253410/540231;v11183\
    /253410/540231 v11408/253410/540231;v11149/253410/540231 v11374/253410/540231;v11149/254310/54\
    0321 v11374/254310/540321"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10946 v11021;v11216 v11441;v11223 v11448;v11095 v\
      11320;v11176 v11401;v11135 v11360;v11142 v11367"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10933/520134/231450 v11015/253401/450231;v10946/520134/231450 v11021\
    /253401/450231;v11216/253410/540231 v11441/253410/540231;v11223/253410/540231 v11448/253410/54\
    0231;v11095/253410/540231 v11320/253410/540231;v11176/253410/540231 v11401/253410/540231;v1113\
    5/253410/540231 v11360/253410/540231;v11142/254310/540321 v11367/254310/540321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v11223 v11448;v11216 v11441;v11095 v11320;v11176 v1140\
    1;v11142 v11367;v11135 v11360"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933/521034/321450 v11015/254301/450321;v11223/254310/540321 v1144\
    8/254310/540321;v11216/254310/540321 v11441/254310/540321;v11095/254310/540321 v11320/254310/5\
    40321;v11176/254310/540321 v11401/254310/540321;v11142/253410/540231 v11367/253410/540231;v111\
    35/254310/540321 v11360/254310/540321"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11601 v11756;v11518 v11673;v11588 v11743;v11563 v117\
    18;v11570 v11725"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/253401/450231 v11750/253401/450231;v11601/253401/450231 v117\
    56/253401/450231;v11518/253410/540231 v11673/253410/540231;v11588/253410/540231 v11743/253410/\
    540231;v11563/253410/540231 v11718/253410/540231;v11570/254310/540321 v11725/254310/540321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11588 v11743;v11570 v11725;v11563 v11\
    718"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/254301/450321 v11750/254301/450321;v11518/254310/540321 v11\
    673/254310/540321;v11588/254310/540321 v11743/254310/540321;v11570/253410/540231 v11725/253410\
    /540231;v11563/254310/540321 v11718/254310/540321"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11512 v11667;v11505 v11660;v11505 v11660"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/253401/450231 v11655/253401/450231;v11512/253401/450231 v1\
    1667/253401/450231;v11505/253401/450231 v11660/253401/450231;v11505/254301/450321 v11660/25430\
    1/450321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11556 v11711;v11556 v11711"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/253401/450231 v11738/253401/450231;v11556/253410/540231 v\
    11711/253410/540231;v11556/254310/540321 v11711/254310/540321"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11551 v11706"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/253401/450231 v11700/253401/450231;v11551/253401/450231 \
    v11706/253401/450231"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/254301/450321 v11700/254301/450321"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock166.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05409 v06256;v05421 v06263;v05428 v06\
    277;v05442 v06284;v05581 v06508;v05588 v06515;v05504 v06417;v05595 v06529;v05602 v06536;v0544\
    9 v06298;v05421 v06263;v05454 v06312;v05459 v06319;v05616 v06550;v05588 v06515;v05511 v06424;v\
    05623 v06564;v05630 v06571;v07594 v07841;v07601 v07848;v07581 v07768;v07607 v07801;v07612 v078\
    08;v07678 v08041;v07685 v08048;v07637 v07898;v07665 v07968;v07691 v08001;v07696 v08008"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v04098/014523/014523 v04596/034512/045123;v04104/014523/014523 v04602/034512/045123;v04079/014\
    532/015423 v04571/034521/054123;v04109/014532/015423 v04613/034521/054123;v05409/013542/01524\
    3 v06256/034521/054123;v05421/013542/015243 v06263/034521/054123;v05428/013542/015243 v06277/0\
    34521/054123;v05442/013542/015243 v06284/034521/054123;v05581/024531/051423 v06508/034521/0541\
    23;v05588/024531/051423 v06515/034521/054123;v05504/024531/051423 v06417/034521/054123;v05595/\
    024531/051423 v06529/034521/054123;v05602/024531/051423 v06536/034521/054123;v05449/015342/015\
    342 v06298/035421/054132;v05421/015342/015342 v06263/035421/054132;v05454/015342/015342 v06312\
    /035421/054132;v05459/025431/051432 v06319/035421/054132;v05616/025431/051432 v06550/035421/05\
    4132;v05588/025431/051432 v06515/035421/054132;v05511/025431/051432 v06424/035421/054132;v0562\
    3/025431/051432 v06564/035421/054132;v05630/025431/051432 v06571/035421/054132;v07594/024531/0\
    51423 v07841/134520/504123;v07601/024531/051423 v07848/134520/504123;v07581/134520/504123 v077\
    68/134520/504123;v07607/024531/051423 v07801/134520/504123;v07612/024531/051423 v07808/135420/\
    504132;v07678/024531/051423 v08041/134520/504123;v07685/024531/051423 v08048/134520/504123;v07\
    637/024531/051423 v07898/134520/504123;v07665/134520/504123 v07968/134520/504123;v07691/024531\
    /051423 v08001/134520/504123;v07696/024531/051423 v08008/135420/504132"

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
    ";v04098 v04596;v04079 v04571;v04109 v04613;v05421 v06263;v05449 v06298;v05454 v06312;v05459 v0\
    6319;v05588 v06515;v05616 v06550;v05511 v06424;v05623 v06564;v05630 v06571;v05421 v06263;v0540\
    9 v06256;v05428 v06277;v05442 v06284;v05588 v06515;v05581 v06508;v05504 v06417;v05595 v06529;v\
    05602 v06536;v07601 v07848;v07594 v07841;v07581 v07768;v07612 v07808;v07607 v07801;v07685 v080\
    48;v07678 v08041;v07637 v07898;v07665 v07968;v07696 v08008;v07691 v08001"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v04098/015423/014532 v04596/035412/045132;v04079/015432/015432 v04571/035421/054132;v04109/01\
    5432/015432 v04613/035421/054132;v05421/013542/015243 v06263/034521/054123;v05449/013542/01524\
    3 v06298/034521/054123;v05454/013542/015243 v06312/034521/054123;v05459/024531/051423 v06319/0\
    34521/054123;v05588/024531/051423 v06515/034521/054123;v05616/024531/051423 v06550/034521/0541\
    23;v05511/024531/051423 v06424/034521/054123;v05623/024531/051423 v06564/034521/054123;v05630/\
    024531/051423 v06571/034521/054123;v05421/015342/015342 v06263/035421/054132;v05409/015342/015\
    342 v06256/035421/054132;v05428/015342/015342 v06277/035421/054132;v05442/015342/015342 v06284\
    /035421/054132;v05588/025431/051432 v06515/035421/054132;v05581/025431/051432 v06508/035421/05\
    4132;v05504/025431/051432 v06417/035421/054132;v05595/025431/051432 v06529/035421/054132;v0560\
    2/025431/051432 v06536/035421/054132;v07601/024531/051423 v07848/134520/504123;v07594/025431/0\
    51432 v07841/135420/504132;v07581/135420/504132 v07768/135420/504132;v07612/025431/051432 v078\
    08/134520/504123;v07607/025431/051432 v07801/135420/504132;v07685/024531/051423 v08048/134520/\
    504123;v07678/025431/051432 v08041/135420/504132;v07637/025431/051432 v07898/135420/504132;v07\
    665/135420/504132 v07968/135420/504132;v07696/025431/051432 v08008/134520/504123;v07691/025431\
    /051432 v08001/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v04074 v04566;v04092 v04590;v05416 v06214;v05421 v06221;v05428 v06235;v05435 v06242;v05546 v\
    06466;v05553 v06473;v05497 v06410;v05560 v06487;v05567 v06494;v05421 v06221;v05416 v06214;v054\
    28 v06235;v05435 v06242;v05553 v06473;v05546 v06466;v05497 v06410;v05560 v06487;v05567 v06494;\
    v07570 v07828;v07570 v07828;v07577 v07762;v07581 v07794;v07581 v07794;v07654 v08028;v07654 v08\
    028;v07631 v07892;v07661 v07962;v07665 v07994;v07665 v07994"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v04074/014523/014523 v04566/034512/045123;v04092/014523/014523 v04590/034512/045123;v05416/0\
    13542/015243 v06214/034521/054123;v05421/024531/051423 v06221/034521/054123;v05428/024531/0514\
    23 v06235/034521/054123;v05435/024531/051423 v06242/034521/054123;v05546/024531/051423 v06466/\
    034521/054123;v05553/024531/051423 v06473/034521/054123;v05497/024531/051423 v06410/034521/054\
    123;v05560/024531/051423 v06487/034521/054123;v05567/024531/051423 v06494/034521/054123;v05421\
    /025431/051432 v06221/035421/054132;v05416/015342/015342 v06214/035421/054132;v05428/025431/05\
    1432 v06235/035421/054132;v05435/025431/051432 v06242/035421/054132;v05553/025431/051432 v0647\
    3/035421/054132;v05546/025431/051432 v06466/035421/054132;v05497/025431/051432 v06410/035421/0\
    54132;v05560/025431/051432 v06487/035421/054132;v05567/025431/051432 v06494/035421/054132;v075\
    70/024531/051423 v07828/134520/504123;v07570/025431/051432 v07828/135420/504132;v07577/024531/\
    051423 v07762/134520/504123;v07581/024531/051423 v07794/134520/504123;v07581/025431/051432 v07\
    794/135420/504132;v07654/024531/051423 v08028/134520/504123;v07654/025431/051432 v08028/135420\
    /504132;v07631/024531/051423 v07892/134520/504123;v07661/024531/051423 v07962/134520/504123;v0\
    7665/024531/051423 v07994/134520/504123;v07665/025431/051432 v07994/135420/504132"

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
    ";;;v04122 v04637;v05435 v06291;v05459 v06326;v05471 v06375;v05485 v06389;v05609 v06543;v0\
      5637 v06578;v05532 v06452;v05658 v06627;v05672 v06641;v05459 v06326;v05435 v06291;v0547\
      1 v06375;v05485 v06389;v05637 v06578;v05609 v06543;v05532 v06452;v05658 v06627;v05672 v0\
      6641;v07616 v07854;v07616 v07854;v07588 v07775;v07616 v07815;v07616 v07815;v07700 v08054\
      \x3bv07700 v08054;v07644 v07905;v07672 v07975;v07700 v08015;v07700 v08015"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v04122/014523/014523 v04637/034512/045123;v05435/013542/015243 v06291/034521/054123;v05459/\
    013542/015243 v06326/034521/054123;v05471/013542/015243 v06375/034521/054123;v05485/013542/015\
    243 v06389/034521/054123;v05609/024531/051423 v06543/034521/054123;v05637/024531/051423 v06578\
    /034521/054123;v05532/024531/051423 v06452/034521/054123;v05658/024531/051423 v06627/034521/05\
    4123;v05672/024531/051423 v06641/034521/054123;v05459/015342/015342 v06326/035421/054132;v0543\
    5/015342/015342 v06291/035421/054132;v05471/015342/015342 v06375/035421/054132;v05485/015342/0\
    15342 v06389/035421/054132;v05637/025431/051432 v06578/035421/054132;v05609/025431/051432 v065\
    43/035421/054132;v05532/025431/051432 v06452/035421/054132;v05658/025431/051432 v06627/035421/\
    054132;v05672/025431/051432 v06641/035421/054132;v07616/024531/051423 v07854/134520/504123;v07\
    616/025431/051432 v07854/135420/504132;v07588/134520/504123 v07775/134520/504123;v07616/134520\
    /504123 v07815/134520/504123;v07616/135420/504132 v07815/135420/504132;v07700/024531/051423 v0\
    8054/134520/504123;v07700/025431/051432 v08054/135420/504132;v07644/024531/051423 v07905/13452\
    0/504123;v07672/134520/504123 v07975/134520/504123;v07700/134520/504123 v08015/134520/504123;v\
    07700/135420/504132 v08015/135420/504132"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07011 v08538;v07031 v08544;v07024 v08563;v07017 v08556;v08227 v08712;v08239 v08719;v0823\
    4 v08663;v08260 v08740;v08246 v08733;v09492 v09600;v09496 v09607;v09501 v09586;v09504 v09560;v\
    09534 v09706;v09541 v09713;v09513 v09638;v09548 v09678;v09553 v09692;v09758 v10030;v09785 v100\
    37;v09770 v09967;v09747 v09890;v09781 v09932;v09981 v10178;v09988 v10185;v09827 v10084;v09918 \
    v10150;v09876 v10124;v09953 v10164"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07011/210345/210345 v08538/043512/045213;v07031/210345/210345 v08544/043512/045213;v07024\
    /210354/210354 v08563/043521/054213;v07017/210354/210354 v08556/043521/054213;v08227/021543/02\
    1543 v08712/043521/054213;v08239/021543/021543 v08719/043521/054213;v08234/021543/021543 v0866\
    3/043521/054213;v08260/021543/021543 v08740/043521/054213;v08246/021543/021543 v08733/043521/0\
    54213;v09492/410253/213504 v09600/253410/540231;v09496/035412/045132 v09607/254301/450321;v095\
    01/301254/123054 v09586/253410/540231;v09504/521034/321450 v09560/253410/540231;v09534/034521/\
    054123 v09706/143520/504213;v09541/034521/054123 v09713/143520/504213;v09513/034521/054123 v09\
    638/143520/504213;v09548/034521/054123 v09678/143520/504213;v09553/034521/054123 v09692/253410\
    /540231;v09758/410253/213504 v10030/253410/540231;v09785/410253/213504 v10037/253410/540231;v0\
    9770/143520/504213 v09967/253410/540231;v09747/410253/213504 v09890/253410/540231;v09781/25341\
    0/540231 v09932/253410/540231;v09981/143520/504213 v10178/143520/504213;v09988/143520/504213 v\
    10185/143520/504213;v09827/143520/504213 v10084/143520/504213;v09918/143520/504213 v10150/1435\
    20/504213;v09876/143520/504213 v10124/143520/504213;v09953/143520/504213 v10164/253410/540231"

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
    ";;;;;v07091 v08570;v07084 v08589;v07064 v08582;v08239 v08719;v08274 v08761;v08239 v08670;v0828\
    4 v08782;v08279 v08775;v09496 v09607;v09492 v09600;v09504 v09593;v09496 v09567;v09541 v09713;v\
    09574 v09732;v09520 v09645;v09553 v09685;v09581 v09699;v09785 v10037;v09792 v10044;v09774 v099\
    74;v09754 v09897;v09785 v09939;v09988 v10185;v10009 v10204;v09834 v10091;v09925 v10157;v09883 \
    v10131;v09960 v10171"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07091/210345/210345 v08570/043512/045213;v07084/210354/210354 v08589/043521/054213;v0706\
    4/210354/210354 v08582/043521/054213;v08239/021543/021543 v08719/043521/054213;v08274/021543/0\
    21543 v08761/043521/054213;v08239/043521/054213 v08670/043521/054213;v08284/043521/054213 v087\
    82/043521/054213;v08279/021543/021543 v08775/043521/054213;v09496/035412/045132 v09607/254301/\
    450321;v09492/412035/312405 v09600/254301/450321;v09504/412035/312405 v09593/253410/540231;v09\
    496/412035/312405 v09567/253410/540231;v09541/034521/054123 v09713/143520/504213;v09574/034521\
    /054123 v09732/143520/504213;v09520/034521/054123 v09645/143520/504213;v09553/143520/504213 v0\
    9685/143520/504213;v09581/034521/054123 v09699/253410/540231;v09785/410253/213504 v10037/25341\
    0/540231;v09792/143520/504213 v10044/253410/540231;v09774/143520/504213 v09974/253410/540231;v\
    09754/143520/504213 v09897/253410/540231;v09785/253410/540231 v09939/253410/540231;v09988/1435\
    20/504213 v10185/143520/504213;v10009/143520/504213 v10204/143520/504213;v09834/143520/504213 \
    v10091/143520/504213;v09925/143520/504213 v10157/143520/504213;v09883/143520/504213 v10131/143\
    520/504213;v09960/143520/504213 v10171/253410/540231"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07078 v08650;v07057 v08636;v08267 v08754;v08291 v08796;v08267 v08705;v08325 v08880;v083\
    08 v08859;v09504 v09593;v09501 v09586;v09496 v09581;v09504 v09553;v09560 v09725;v09586 v09739;\
    v09527 v09659;v09567 v09699;v09593 v09685;v09774 v10016;v09796 v10023;v09785 v09960;v09754 v09\
    883;v09774 v09925;v10002 v10197;v10023 v10211;v09848 v10105;v09939 v10171;v09897 v10131;v0997\
    4 v10157"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07078/210345/210345 v08650/043512/045213;v07057/210354/210354 v08636/043521/054213;v082\
    67/021543/021543 v08754/043521/054213;v08291/021543/021543 v08796/043521/054213;v08267/043521/\
    054213 v08705/043521/054213;v08325/043521/054213 v08880/043521/054213;v08308/021543/021543 v08\
    859/043521/054213;v09504/410253/213504 v09593/254301/450321;v09501/302145/132045 v09586/254301\
    /450321;v09496/302145/132045 v09581/254301/450321;v09504/302145/132045 v09553/253410/540231;v0\
    9560/034521/054123 v09725/143520/504213;v09586/034521/054123 v09739/143520/504213;v09527/03452\
    1/054123 v09659/143520/504213;v09567/143520/504213 v09699/143520/504213;v09593/143520/504213 v\
    09685/253410/540231;v09774/410253/213504 v10016/253410/540231;v09796/143520/504213 v10023/2534\
    10/540231;v09785/143520/504213 v09960/253410/540231;v09754/253410/540231 v09883/253410/540231;\
    v09774/253410/540231 v09925/253410/540231;v10002/143520/504213 v10197/143520/504213;v10023/143\
    520/504213 v10211/143520/504213;v09848/143520/504213 v10105/143520/504213;v09939/143520/50421\
    3 v10171/143520/504213;v09897/143520/504213 v10131/253410/540231;v09974/143520/504213 v10157/2\
    53410/540231"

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
    ";;;;;;;v07044 v08630;v08253 v08747;v08284 v08789;v08260 v08698;v08320 v08873;v08301 v0885\
      2;v09496 v09567;v09504 v09560;v09504 v09553;v09501 v09548;v09567 v09720;v09593 v09725;v0\
      9527 v09652;v09560 v09692;v09586 v09678;v09765 v09995;v09774 v10002;v09781 v09953;v0974\
      7 v09876;v09770 v09918;v09995 v10192;v10016 v10197;v09841 v10098;v09932 v10164;v09890 v1\
      0124;v09967 v10150"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07044/210345/210345 v08630/043512/045213;v08253/021543/021543 v08747/043521/05421\
      3;v08284/021543/021543 v08789/043521/054213;v08260/043521/054213 v08698/043521/054213;v0\
      8320/021543/021543 v08873/043521/054213;v08301/021543/021543 v08852/043521/054213;v09496\
      /410253/213504 v09567/254301/450321;v09504/520143/231540 v09560/254301/450321;v09504/301\
      254/123054 v09553/254301/450321;v09501/520143/231540 v09548/254301/450321;v09567/034521/\
      054123 v09720/143520/504213;v09593/034521/054123 v09725/253410/540231;v09527/143520/5042\
      13 v09652/143520/504213;v09560/143520/504213 v09692/143520/504213;v09586/143520/504213 v\
      09678/253410/540231;v09765/410253/213504 v09995/253410/540231;v09774/520143/231540 v1000\
      2/253410/540231;v09781/143520/504213 v09953/253410/540231;v09747/520143/231540 v09876/25\
      3410/540231;v09770/253410/540231 v09918/253410/540231;v09995/143520/504213 v10192/143520\
      /504213;v10016/143520/504213 v10197/253410/540231;v09841/143520/504213 v10098/143520/504\
      213;v09932/143520/504213 v10164/143520/504213;v09890/143520/504213 v10124/253410/540231;\
      v09967/143520/504213 v10150/253410/540231"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08398 v08976;v08350 v08921;v08411 v08995;v08404 v08988;v09574 v09732;v0\
    9541 v09713;v09586 v09739;v09593 v09725;v09666 v10247;v09673 v10254;v09624 v10226;v09678 v1025\
    9;v09685 v10264;v10373 v10705;v10380 v10712;v10326 v10607;v10293 v10516;v10340 v10565;v10656 v\
    10891;v10663 v10898;v10446 v10766;v10551 v10844;v10502 v10811;v10593 v10858"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/043512/045213 v08970/043512/045213;v08398/043512/045213 v08976/043512/045213;v0\
    8350/043521/054213 v08921/043521/054213;v08411/043521/054213 v08995/043521/054213;v08404/04352\
    1/054213 v08988/043521/054213;v09574/035412/045132 v09732/145302/405312;v09541/035412/045132 v\
    09713/145302/405312;v09586/035412/045132 v09739/145302/405312;v09593/035412/045132 v09725/2543\
    01/450321;v09666/034521/054123 v10247/034521/054123;v09673/035412/045132 v10254/035412/045132;\
    v09624/034521/054123 v10226/034521/054123;v09678/034521/054123 v10259/034521/054123;v09685/034\
    521/054123 v10264/034521/054123;v10373/143520/504213 v10705/253410/540231;v10380/143520/50421\
    3 v10712/253410/540231;v10326/143520/504213 v10607/253410/540231;v10293/143520/504213 v10516/2\
    53410/540231;v10340/253410/540231 v10565/253410/540231;v10656/143520/504213 v10891/143520/5042\
    13;v10663/143520/504213 v10898/143520/504213;v10446/143520/504213 v10766/143520/504213;v10551/\
    143520/504213 v10844/143520/504213;v10502/143520/504213 v10811/143520/504213;v10593/143520/504\
    213 v10858/253410/540231"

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
    ";;;;;;;;;v08418 v09002;v08357 v08928;v08431 v09021;v08424 v09014;v09541 v09713;v09534 v09706;v\
    09560 v09725;v09567 v09720;v09673 v10254;v09666 v10247;v09631 v10233;v09692 v10264;v09699 v102\
    71;v10380 v10712;v10399 v10719;v10333 v10614;v10300 v10523;v10347 v10572;v10663 v10898;v10684 \
    v10917;v10453 v10773;v10558 v10851;v10509 v10818;v10600 v10865"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08418/043512/045213 v09002/043512/045213;v08357/043521/054213 v08928/043521/054\
      213;v08431/043521/054213 v09021/043521/054213;v08424/043521/054213 v09014/043521/054213;\
      v09541/035412/045132 v09713/145302/405312;v09534/035412/045132 v09706/145302/405312;v095\
      60/035412/045132 v09725/145302/405312;v09567/035412/045132 v09720/145302/405312;v09673/0\
      35412/045132 v10254/035412/045132;v09666/035412/045132 v10247/035412/045132;v09631/03452\
      1/054123 v10233/034521/054123;v09692/035412/045132 v10264/143520/504213;v09699/035412/04\
      5132 v10271/035412/045132;v10380/143520/504213 v10712/253410/540231;v10399/143520/50421\
      3 v10719/253410/540231;v10333/143520/504213 v10614/253410/540231;v10300/143520/504213 v1\
      0523/253410/540231;v10347/253410/540231 v10572/253410/540231;v10663/143520/504213 v10898\
      /143520/504213;v10684/143520/504213 v10917/143520/504213;v10453/143520/504213 v10773/143\
      520/504213;v10558/143520/504213 v10851/143520/504213;v10509/143520/504213 v10818/143520/\
      504213;v10600/143520/504213 v10865/253410/540231"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block166.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08344 v08915;v08385 v08963;v08378 v08956;v09520 v09645;v09513 v09638;v09527 v09659;\
    v09527 v09652;v09631 v10233;v09624 v10226;v09619 v10221;v09652 v10240;v09659 v10240;v10359 v10\
    642;v10366 v10649;v10319 v10586;v10288 v10495;v10319 v10544;v10628 v10877;v10635 v10884;v1043\
    9 v10759;v10544 v10837;v10495 v10806;v10586 v10837"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08344/043512/045213 v08915/043512/045213;v08385/043512/045213 v08963/043512/045213;\
    v08378/043512/045213 v08956/043512/045213;v09520/035412/045132 v09645/145302/405312;v09513/035\
    412/045132 v09638/145302/405312;v09527/035412/045132 v09659/145302/405312;v09527/145302/40531\
    2 v09652/145302/405312;v09631/035412/045132 v10233/035412/045132;v09624/035412/045132 v10226/0\
    35412/045132;v09619/035412/045132 v10221/035412/045132;v09652/035412/045132 v10240/035412/0451\
    32;v09659/035412/045132 v10240/145302/405312;v10359/143520/504213 v10642/253410/540231;v10366/\
    143520/504213 v10649/253410/540231;v10319/143520/504213 v10586/253410/540231;v10288/143520/504\
    213 v10495/253410/540231;v10319/253410/540231 v10544/253410/540231;v10628/143520/504213 v10877\
    /143520/504213;v10635/143520/504213 v10884/143520/504213;v10439/143520/504213 v10759/143520/50\
    4213;v10544/143520/504213 v10837/143520/504213;v10495/143520/504213 v10806/143520/504213;v1058\
    6/143520/504213 v10837/253410/540231"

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
    ";;;;;;;;;;;v08472 v09082;v08458 v09068;v09553 v09685;v09548 v09678;v09567 v09699;v09560 v\
      09692;v09692 v10264;v09678 v10259;v09652 v10240;v09720 v10271;v09725 v10264;v10392 v1069\
      1;v10406 v10698;v10347 v10600;v10300 v10509;v10333 v10558;v10677 v10910;v10698 v10924;v1\
      0467 v10787;v10572 v10865;v10523 v10818;v10614 v10851"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08472/043512/045213 v09082/043512/045213;v08458/043521/054213 v09068/043521/0\
      54213;v09553/145302/405312 v09685/145302/405312;v09548/035412/045132 v09678/145302/40531\
      2;v09567/145302/405312 v09699/145302/405312;v09560/145302/405312 v09692/145302/405312;v0\
      9692/034521/054123 v10264/145302/405312;v09678/035412/045132 v10259/035412/045132;v09652\
      /034521/054123 v10240/034521/054123;v09720/035412/045132 v10271/145302/405312;v09725/035\
      412/045132 v10264/253410/540231;v10392/143520/504213 v10691/253410/540231;v10406/143520/\
      504213 v10698/253410/540231;v10347/143520/504213 v10600/253410/540231;v10300/253410/5402\
      31 v10509/253410/540231;v10333/253410/540231 v10558/253410/540231;v10677/143520/504213 v\
      10910/143520/504213;v10698/143520/504213 v10924/143520/504213;v10467/143520/504213 v1078\
      7/143520/504213;v10572/143520/504213 v10865/143520/504213;v10523/143520/504213 v10818/25\
      3410/540231;v10614/143520/504213 v10851/253410/540231"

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

end EN.Certificate.ReplayGluingRows.Block166.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block166 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block166



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block166.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block166.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block166.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block166.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block166.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block166.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block166.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block166.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block166
end
end
