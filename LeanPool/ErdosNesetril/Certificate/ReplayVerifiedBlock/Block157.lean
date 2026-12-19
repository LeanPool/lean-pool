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

/-! Check gluing witnesses and assemble the verified table for block 157. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock157.B0001 -/
section
/- ENReplay.Batches.GluingBlock157.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08472 v09082;v09553 v09685;v09548 v09678;v09567 v09699;v09560 v09692;v09692 v1026\
    4;v09678 v10259;v09652 v10240;v09720 v10271;v09725 v10264;v10392 v10691;v10406 v10698;v10300 v\
    10509;v10347 v10600;v10333 v10558;v10677 v10910;v10698 v10924;v10467 v10787;v10523 v10818;v105\
    72 v10865;v10614 v10851"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08472/034512/045123 v09082/034512/045123;v09553/154302/405321 v09685/154302/40532\
    1;v09548/053412/045231 v09678/154302/405321;v09567/154302/405321 v09699/154302/405321;v09560/1\
    54302/405321 v09692/154302/405321;v09692/043521/054213 v10264/154302/405321;v09678/053412/0452\
    31 v10259/053412/045231;v09652/043521/054213 v10240/043521/054213;v09720/053412/045231 v10271/\
    154302/405321;v09725/053412/045231 v10264/235410/540132;v10392/134520/504123 v10691/235410/540\
    132;v10406/134520/504123 v10698/235410/540132;v10300/235410/540132 v10509/235410/540132;v10347\
    /134520/504123 v10600/235410/540132;v10333/235410/540132 v10558/235410/540132;v10677/134520/50\
    4123 v10910/134520/504123;v10698/134520/504123 v10924/134520/504123;v10467/134520/504123 v1078\
    7/134520/504123;v10523/134520/504123 v10818/235410/540132;v10572/134520/504123 v10865/134520/5\
    04123;v10614/134520/504123 v10851/235410/540132"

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
    19;v08239 v08670;v08284 v08782;v08279 v08775;v09792 v10044;v09785 v10037;v09785 v09939;v09774 \
    v09974;v09754 v09897;v10009 v10204;v09988 v10185;v09834 v10091;v09960 v10171;v09925 v10157;v09\
    883 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07091/231045/320145 v08570/054312/045321;v07031/231045/320145 v08544/054312/0453\
    21;v07084/231054/320154 v08589/054321/054321;v07064/231054/320154 v08582/054321/054321;v08274/\
    052143/032541 v08761/054321/054321;v08239/052143/032541 v08719/054321/054321;v08239/054321/054\
    321 v08670/054321/054321;v08284/054321/054321 v08782/054321/054321;v08279/052143/032541 v08775\
    /054321/054321;v09792/154320/504321 v10044/245310/540312;v09785/421053/321504 v10037/245310/54\
    0312;v09785/245310/540312 v09939/245310/540312;v09774/154320/504321 v09974/245310/540312;v0975\
    4/154320/504321 v09897/245310/540312;v10009/154320/504321 v10204/154320/504321;v09988/154320/5\
    04321 v10185/154320/504321;v09834/154320/504321 v10091/154320/504321;v09960/154320/504321 v101\
    71/245310/540312;v09925/154320/504321 v10157/154320/504321;v09883/154320/504321 v10131/154320/\
    504321"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07011 v08538;v07024 v08563;v07017 v08556;v08239 v08719;v08227 v08712;v08234 v08\
    663;v08260 v08740;v08246 v08733;v09785 v10037;v09758 v10030;v09781 v09932;v09770 v09967;v0974\
    7 v09890;v09988 v10185;v09981 v10178;v09827 v10084;v09953 v10164;v09918 v10150;v09876 v10124"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07011/231045/320145 v08538/054312/045321;v07024/231054/320154 v08563/054321/054\
    321;v07017/231054/320154 v08556/054321/054321;v08239/052143/032541 v08719/054321/054321;v08227\
    /052143/032541 v08712/054321/054321;v08234/052143/032541 v08663/054321/054321;v08260/052143/03\
    2541 v08740/054321/054321;v08246/052143/032541 v08733/054321/054321;v09785/421053/321504 v1003\
    7/245310/540312;v09758/421053/321504 v10030/245310/540312;v09781/245310/540312 v09932/245310/5\
    40312;v09770/154320/504321 v09967/245310/540312;v09747/421053/321504 v09890/245310/540312;v099\
    88/154320/504321 v10185/154320/504321;v09981/154320/504321 v10178/154320/504321;v09827/154320/\
    504321 v10084/154320/504321;v09953/154320/504321 v10164/245310/540312;v09918/154320/504321 v10\
    150/154320/504321;v09876/154320/504321 v10124/154320/504321"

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
    8880;v08308 v08859;v09796 v10023;v09774 v10016;v09774 v09925;v09785 v09960;v09754 v09883;v1002\
    3 v10211;v10002 v10197;v09848 v10105;v09974 v10157;v09939 v10171;v09897 v10131"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07078/231045/320145 v08650/054312/045321;v07057/231054/320154 v08636/054321/05\
    4321;v08291/052143/032541 v08796/054321/054321;v08267/052143/032541 v08754/054321/054321;v0826\
    7/054321/054321 v08705/054321/054321;v08325/054321/054321 v08880/054321/054321;v08308/052143/0\
    32541 v08859/054321/054321;v09796/154320/504321 v10023/245310/540312;v09774/421053/321504 v100\
    16/245310/540312;v09774/245310/540312 v09925/245310/540312;v09785/154320/504321 v09960/245310/\
    540312;v09754/245310/540312 v09883/245310/540312;v10023/154320/504321 v10211/154320/504321;v10\
    002/154320/504321 v10197/154320/504321;v09848/154320/504321 v10105/154320/504321;v09974/154320\
    /504321 v10157/245310/540312;v09939/154320/504321 v10171/154320/504321;v09897/154320/504321 v1\
    0131/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v08284 v08789;v08253 v08747;v08260 v08698;v08320 v08873;v08301 v\
    08852;v09774 v10002;v09765 v09995;v09770 v09918;v09781 v09953;v09747 v09876;v10016 v10197;v099\
    95 v10192;v09841 v10098;v09967 v10150;v09932 v10164;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/231045/320145 v08630/054312/045321;v08284/052143/032541 v08789/054321/0\
    54321;v08253/052143/032541 v08747/054321/054321;v08260/054321/054321 v08698/054321/054321;v083\
    20/052143/032541 v08873/054321/054321;v08301/052143/032541 v08852/054321/054321;v09774/512043/\
    312540 v10002/245310/540312;v09765/421053/321504 v09995/245310/540312;v09770/245310/540312 v09\
    918/245310/540312;v09781/154320/504321 v09953/245310/540312;v09747/512043/312540 v09876/245310\
    /540312;v10016/154320/504321 v10197/245310/540312;v09995/154320/504321 v10192/154320/504321;v0\
    9841/154320/504321 v10098/154320/504321;v09967/154320/504321 v10150/245310/540312;v09932/15432\
    0/504321 v10164/154320/504321;v09890/154320/504321 v10124/245310/540312"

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
    v10719;v10380 v10712;v10347 v10572;v10333 v10614;v10300 v10523;v10684 v10917;v10663 v10898;v10\
    453 v10773;v10600 v10865;v10558 v10851;v10509 v10818"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v08418/054312/045321 v09002/054312/045321;v08398/054312/045321 v08976/054312/\
    045321;v08357/054321/054321 v08928/054321/054321;v08431/054321/054321 v09021/054321/054321;v08\
    424/054321/054321 v09014/054321/054321;v10399/154320/504321 v10719/245310/540312;v10380/154320\
    /504321 v10712/245310/540312;v10347/245310/540312 v10572/245310/540312;v10333/154320/504321 v1\
    0614/245310/540312;v10300/154320/504321 v10523/245310/540312;v10684/154320/504321 v10917/15432\
    0/504321;v10663/154320/504321 v10898/154320/504321;v10453/154320/504321 v10773/154320/504321;v\
    10600/154320/504321 v10865/245310/540312;v10558/154320/504321 v10851/154320/504321;v10509/1543\
    20/504321 v10818/154320/504321"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08411 v08995;v08404 v08988;v10380 v10712;v1037\
    3 v10705;v10340 v10565;v10326 v10607;v10293 v10516;v10663 v10898;v10656 v10891;v10446 v10766;v\
    10593 v10858;v10551 v10844;v10502 v10811"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v08392/054312/045321 v08970/054312/045321;v08350/054321/054321 v08921/054321\
    /054321;v08411/054321/054321 v08995/054321/054321;v08404/054321/054321 v08988/054321/054321;v1\
    0380/154320/504321 v10712/245310/540312;v10373/154320/504321 v10705/245310/540312;v10340/24531\
    0/540312 v10565/245310/540312;v10326/154320/504321 v10607/245310/540312;v10293/154320/504321 v\
    10516/245310/540312;v10663/154320/504321 v10898/154320/504321;v10656/154320/504321 v10891/1543\
    20/504321;v10446/154320/504321 v10766/154320/504321;v10593/154320/504321 v10858/245310/540312;\
    v10551/154320/504321 v10844/154320/504321;v10502/154320/504321 v10811/154320/504321"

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
    9 v10544;v10319 v10586;v10288 v10495;v10635 v10884;v10628 v10877;v10439 v10759;v10586 v10837;v\
    10544 v10837;v10495 v10806"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v08344/054312/045321 v08915/054312/045321;v08385/054312/045321 v08963/\
      054312/045321;v08378/054312/045321 v08956/054312/045321;v10366/154320/504321 v10649/2453\
      10/540312;v10359/154320/504321 v10642/245310/540312;v10319/245310/540312 v10544/245310/5\
      40312;v10319/154320/504321 v10586/245310/540312;v10288/154320/504321 v10495/245310/54031\
      2;v10635/154320/504321 v10884/154320/504321;v10628/154320/504321 v10877/154320/504321;v1\
      0439/154320/504321 v10759/154320/504321;v10586/154320/504321 v10837/245310/540312;v10544\
      /154320/504321 v10837/154320/504321;v10495/154320/504321 v10806/154320/504321"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v08472 v09082;v08458 v09068;v10406 v10698;v10392 v10691;v10333 v10558;v103\
    47 v10600;v10300 v10509;v10698 v10924;v10677 v10910;v10467 v10787;v10614 v10851;v10572 v10865;\
    v10523 v10818"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v08472/054312/045321 v09082/054312/045321;v08458/054321/054321 v09068/0543\
    21/054321;v10406/154320/504321 v10698/245310/540312;v10392/154320/504321 v10691/245310/540312;\
    v10333/245310/540312 v10558/245310/540312;v10347/154320/504321 v10600/245310/540312;v10300/245\
    310/540312 v10509/245310/540312;v10698/154320/504321 v10924/154320/504321;v10677/154320/50432\
    1 v10910/154320/504321;v10467/154320/504321 v10787/154320/504321;v10614/154320/504321 v10851/2\
    45310/540312;v10572/154320/504321 v10865/154320/504321;v10523/154320/504321 v10818/245310/5403\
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
    ";;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10392 v10677;v10387 v10670;v10326 v10551;v10340 v10593;v10\
    293 v10502;v10691 v10910;v10670 v10905;v10460 v10780;v10607 v10844;v10565 v10858;v10516 v10811"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v08452/054312/045321 v09062/054312/045321;v10392/245310/540312 v1067\
      7/245310/540312;v10387/154320/504321 v10670/245310/540312;v10326/245310/540312 v10551/24\
      5310/540312;v10340/154320/504321 v10593/245310/540312;v10293/245310/540312 v10502/245310\
      /540312;v10691/154320/504321 v10910/245310/540312;v10670/154320/504321 v10905/154320/504\
      321;v10460/154320/504321 v10780/154320/504321;v10607/154320/504321 v10844/245310/540312;\
      v10565/154320/504321 v10858/154320/504321;v10516/154320/504321 v10811/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10962 v11071;v10939 v11033;v10967 v11058;v10949 v11040;v1\
    1243 v11468;v11250 v11475;v11108 v11333;v11156 v11381;v11189 v11414;v11163 v11388"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v10956/502134/132450 v11065/235401/450132;v10962/502134/132450 v11071/23\
    5401/450132;v10939/502143/132540 v11033/235410/540132;v10967/502143/132540 v11058/235410/54013\
    2;v10949/512043/312540 v11040/245310/540312;v11243/235410/540132 v11468/235410/540132;v11250/2\
    35410/540132 v11475/235410/540132;v11108/235410/540132 v11333/235410/540132;v11156/235410/5401\
    32 v11381/235410/540132;v11189/235410/540132 v11414/235410/540132;v11163/245310/540312 v11388/\
    245310/540312"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v10956 v11065;v10949 v11040;v10967 v11058;v10939 v11033;v11250 v11475;v\
    11243 v11468;v11108 v11333;v11163 v11388;v11189 v11414;v11156 v11381"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v10956/512034/312450 v11065/245301/450312;v10949/502143/132540 v11040/2\
    35410/540132;v10967/512043/312540 v11058/245310/540312;v10939/512043/312540 v11033/245310/5403\
    12;v11250/235410/540132 v11475/235410/540132;v11243/245310/540312 v11468/245310/540312;v11108/\
    245310/540312 v11333/245310/540312;v11163/235410/540132 v11388/235410/540132;v11189/245310/540\
    312 v11414/245310/540312;v11156/245310/540312 v11381/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock157.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11026;v10946 v11021;v11216 v11441;v11223 v11448;\
    v11095 v11320;v11135 v11360;v11176 v11401;v11142 v11367"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v10933/502134/132450 v11015/235401/450132;v10949/235401/450132 v11026/\
    235401/450132;v10946/502134/132450 v11021/235401/450132;v11216/235410/540132 v11441/235410/540\
    132;v11223/235410/540132 v11448/235410/540132;v11095/235410/540132 v11320/235410/540132;v11135\
    /235410/540132 v11360/235410/540132;v11176/235410/540132 v11401/235410/540132;v11142/245310/54\
    0312 v11367/245310/540312"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10962 v11053;v10949 v11026;v11236 v11461;v11236 v11461;v11102 v\
      11327;v11149 v11374;v11183 v11408;v11149 v11374"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v10962/235401/450132 v11053/235401/450132;v10949/245310/540312 v11026\
    /245310/540312;v11236/235410/540132 v11461/235410/540132;v11236/245310/540312 v11461/245310/54\
    0312;v11102/235410/540132 v11327/235410/540132;v11149/235410/540132 v11374/235410/540132;v1118\
    3/235410/540132 v11408/235410/540132;v11149/245310/540312 v11374/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933 v11015;v11223 v11448;v11216 v11441;v11095 v11320;v11142 v1136\
    7;v11176 v11401;v11135 v11360"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v10933/512034/312450 v11015/245301/450312;v11223/245310/540312 v1144\
    8/245310/540312;v11216/245310/540312 v11441/245310/540312;v11095/245310/540312 v11320/245310/5\
    40312;v11142/235410/540132 v11367/235410/540132;v11176/245310/540312 v11401/245310/540312;v111\
    35/245310/540312 v11360/245310/540312"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11601 v11756;v11518 v11673;v11563 v11718;v11588 v117\
    43;v11570 v11725"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/235401/450132 v11750/235401/450132;v11601/235401/450132 v117\
    56/235401/450132;v11518/235410/540132 v11673/235410/540132;v11563/235410/540132 v11718/235410/\
    540132;v11588/235410/540132 v11743/235410/540132;v11570/245310/540312 v11725/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11570 v11725;v11588 v11743;v11563 v11\
    718"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/245301/450312 v11750/245301/450312;v11518/245310/540312 v11\
    673/245310/540312;v11570/235410/540132 v11725/235410/540132;v11588/245310/540312 v11743/245310\
    /540312;v11563/245310/540312 v11718/245310/540312"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660;v11512 v11667;v11505 v11660"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/235401/450132 v11655/235401/450132;v11505/235401/450132 v1\
    1660/235401/450132;v11512/235401/450132 v11667/235401/450132;v11505/245301/450312 v11660/24530\
    1/450312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11556 v11711;v11551 v11706"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/235401/450132 v11700/235401/450132;v11556/235401/450132 v\
    11711/235401/450132;v11551/235401/450132 v11706/235401/450132"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11556 v11711"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/235401/450132 v11738/235401/450132;v11556/245310/540312 \
    v11711/245310/540312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/245301/450312 v11700/245301/450312"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock157.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v04098 v04596;v04104 v04602;v04079 v04571;v04109 v04613;v05409 v06256;v05421 v06263;v05442 v06\
    284;v05428 v06277;v05581 v06508;v05588 v06515;v05504 v06417;v05602 v06536;v05595 v06529;v0544\
    9 v06298;v05421 v06263;v05454 v06312;v05459 v06319;v05616 v06550;v05588 v06515;v05511 v06424;v\
    05623 v06564;v05630 v06571;v07594 v07841;v07601 v07848;v07607 v07801;v07581 v07768;v07612 v078\
    08;v07678 v08041;v07685 v08048;v07637 v07898;v07691 v08001;v07665 v07968;v07696 v08008"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v04098/041523/024513 v04596/043512/045213;v04104/041523/024513 v04602/043512/045213;v04079/041\
    532/025413 v04571/043521/054213;v04109/041532/025413 v04613/043521/054213;v05409/031542/02514\
    3 v06256/043521/054213;v05421/031542/025143 v06263/043521/054213;v05442/031542/025143 v06284/0\
    43521/054213;v05428/031542/025143 v06277/043521/054213;v05581/042531/052413 v06508/043521/0542\
    13;v05588/042531/052413 v06515/043521/054213;v05504/042531/052413 v06417/043521/054213;v05602/\
    042531/052413 v06536/043521/054213;v05595/042531/052413 v06529/043521/054213;v05449/051342/025\
    341 v06298/053421/054231;v05421/051342/025341 v06263/053421/054231;v05454/051342/025341 v06312\
    /053421/054231;v05459/052431/052431 v06319/053421/054231;v05616/052431/052431 v06550/053421/05\
    4231;v05588/052431/052431 v06515/053421/054231;v05511/052431/052431 v06424/053421/054231;v0562\
    3/052431/052431 v06564/053421/054231;v05630/052431/052431 v06571/053421/054231;v07594/042531/0\
    52413 v07841/143520/504213;v07601/042531/052413 v07848/143520/504213;v07607/042531/052413 v078\
    01/143520/504213;v07581/143520/504213 v07768/143520/504213;v07612/042531/052413 v07808/153420/\
    504231;v07678/042531/052413 v08041/143520/504213;v07685/042531/052413 v08048/143520/504213;v07\
    637/042531/052413 v07898/143520/504213;v07691/042531/052413 v08001/143520/504213;v07665/143520\
    /504213 v07968/143520/504213;v07696/042531/052413 v08008/153420/504231"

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
    ";v04098 v04596;v04079 v04571;v04109 v04613;v05421 v06263;v05449 v06298;v05459 v06319;v05454 v0\
    6312;v05588 v06515;v05616 v06550;v05511 v06424;v05630 v06571;v05623 v06564;v05421 v06263;v0540\
    9 v06256;v05428 v06277;v05442 v06284;v05588 v06515;v05581 v06508;v05504 v06417;v05595 v06529;v\
    05602 v06536;v07601 v07848;v07594 v07841;v07612 v07808;v07581 v07768;v07607 v07801;v07685 v080\
    48;v07678 v08041;v07637 v07898;v07696 v08008;v07665 v07968;v07691 v08001"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v04098/051423/024531 v04596/053412/045231;v04079/051432/025431 v04571/053421/054231;v04109/05\
    1432/025431 v04613/053421/054231;v05421/031542/025143 v06263/043521/054213;v05449/031542/02514\
    3 v06298/043521/054213;v05459/042531/052413 v06319/043521/054213;v05454/031542/025143 v06312/0\
    43521/054213;v05588/042531/052413 v06515/043521/054213;v05616/042531/052413 v06550/043521/0542\
    13;v05511/042531/052413 v06424/043521/054213;v05630/042531/052413 v06571/043521/054213;v05623/\
    042531/052413 v06564/043521/054213;v05421/051342/025341 v06263/053421/054231;v05409/051342/025\
    341 v06256/053421/054231;v05428/051342/025341 v06277/053421/054231;v05442/051342/025341 v06284\
    /053421/054231;v05588/052431/052431 v06515/053421/054231;v05581/052431/052431 v06508/053421/05\
    4231;v05504/052431/052431 v06417/053421/054231;v05595/052431/052431 v06529/053421/054231;v0560\
    2/052431/052431 v06536/053421/054231;v07601/042531/052413 v07848/143520/504213;v07594/052431/0\
    52431 v07841/153420/504231;v07612/052431/052431 v07808/143520/504213;v07581/153420/504231 v077\
    68/153420/504231;v07607/052431/052431 v07801/153420/504231;v07685/042531/052413 v08048/143520/\
    504213;v07678/052431/052431 v08041/153420/504231;v07637/052431/052431 v07898/153420/504231;v07\
    696/052431/052431 v08008/143520/504213;v07665/153420/504231 v07968/153420/504231;v07691/052431\
    /052431 v08001/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v04074 v04566;v04092 v04590;v05416 v06214;v05421 v06221;v05435 v06242;v05428 v06235;v05546 v\
    06466;v05553 v06473;v05497 v06410;v05567 v06494;v05560 v06487;v05421 v06221;v05416 v06214;v054\
    28 v06235;v05435 v06242;v05553 v06473;v05546 v06466;v05497 v06410;v05560 v06487;v05567 v06494;\
    v07570 v07828;v07570 v07828;v07581 v07794;v07577 v07762;v07581 v07794;v07654 v08028;v07654 v08\
    028;v07631 v07892;v07665 v07994;v07661 v07962;v07665 v07994"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v04074/041523/024513 v04566/043512/045213;v04092/041523/024513 v04590/043512/045213;v05416/0\
    31542/025143 v06214/043521/054213;v05421/042531/052413 v06221/043521/054213;v05435/042531/0524\
    13 v06242/043521/054213;v05428/042531/052413 v06235/043521/054213;v05546/042531/052413 v06466/\
    043521/054213;v05553/042531/052413 v06473/043521/054213;v05497/042531/052413 v06410/043521/054\
    213;v05567/042531/052413 v06494/043521/054213;v05560/042531/052413 v06487/043521/054213;v05421\
    /052431/052431 v06221/053421/054231;v05416/051342/025341 v06214/053421/054231;v05428/052431/05\
    2431 v06235/053421/054231;v05435/052431/052431 v06242/053421/054231;v05553/052431/052431 v0647\
    3/053421/054231;v05546/052431/052431 v06466/053421/054231;v05497/052431/052431 v06410/053421/0\
    54231;v05560/052431/052431 v06487/053421/054231;v05567/052431/052431 v06494/053421/054231;v075\
    70/042531/052413 v07828/143520/504213;v07570/052431/052431 v07828/153420/504231;v07581/042531/\
    052413 v07794/143520/504213;v07577/042531/052413 v07762/143520/504213;v07581/052431/052431 v07\
    794/153420/504231;v07654/042531/052413 v08028/143520/504213;v07654/052431/052431 v08028/153420\
    /504231;v07631/042531/052413 v07892/143520/504213;v07665/042531/052413 v07994/143520/504213;v0\
    7661/042531/052413 v07962/143520/504213;v07665/052431/052431 v07994/153420/504231"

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
    ";;;v04122 v04637;v05435 v06291;v05459 v06326;v05485 v06389;v05471 v06375;v05609 v06543;v0\
      5637 v06578;v05532 v06452;v05672 v06641;v05658 v06627;v05459 v06326;v05435 v06291;v0547\
      1 v06375;v05485 v06389;v05637 v06578;v05609 v06543;v05532 v06452;v05658 v06627;v05672 v0\
      6641;v07616 v07854;v07616 v07854;v07616 v07815;v07588 v07775;v07616 v07815;v07700 v08054\
      \x3bv07700 v08054;v07644 v07905;v07700 v08015;v07672 v07975;v07700 v08015"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v04122/041523/024513 v04637/043512/045213;v05435/031542/025143 v06291/043521/054213;v05459/\
    031542/025143 v06326/043521/054213;v05485/031542/025143 v06389/043521/054213;v05471/031542/025\
    143 v06375/043521/054213;v05609/042531/052413 v06543/043521/054213;v05637/042531/052413 v06578\
    /043521/054213;v05532/042531/052413 v06452/043521/054213;v05672/042531/052413 v06641/043521/05\
    4213;v05658/042531/052413 v06627/043521/054213;v05459/051342/025341 v06326/053421/054231;v0543\
    5/051342/025341 v06291/053421/054231;v05471/051342/025341 v06375/053421/054231;v05485/051342/0\
    25341 v06389/053421/054231;v05637/052431/052431 v06578/053421/054231;v05609/052431/052431 v065\
    43/053421/054231;v05532/052431/052431 v06452/053421/054231;v05658/052431/052431 v06627/053421/\
    054231;v05672/052431/052431 v06641/053421/054231;v07616/042531/052413 v07854/143520/504213;v07\
    616/052431/052431 v07854/153420/504231;v07616/143520/504213 v07815/143520/504213;v07588/143520\
    /504213 v07775/143520/504213;v07616/153420/504231 v07815/153420/504231;v07700/042531/052413 v0\
    8054/143520/504213;v07700/052431/052431 v08054/153420/504231;v07644/042531/052413 v07905/14352\
    0/504213;v07700/143520/504213 v08015/143520/504213;v07672/143520/504213 v07975/143520/504213;v\
    07700/153420/504231 v08015/153420/504231"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v07011 v08538;v07031 v08544;v07017 v08556;v07024 v08563;v08227 v08712;v08239 v08719;v0823\
    4 v08663;v08246 v08733;v08260 v08740;v09492 v09600;v09496 v09607;v09501 v09586;v09504 v09560;v\
    09534 v09706;v09541 v09713;v09513 v09638;v09548 v09678;v09553 v09692;v09758 v10030;v09785 v100\
    37;v09747 v09890;v09770 v09967;v09781 v09932;v09981 v10178;v09988 v10185;v09827 v10084;v09876 \
    v10124;v09918 v10150;v09953 v10164"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v07011/201345/120345 v08538/034512/045123;v07031/201345/120345 v08544/034512/045123;v07017\
    /201354/120354 v08556/034521/054123;v07024/201354/120354 v08563/034521/054123;v08227/012543/01\
    2543 v08712/034521/054123;v08239/012543/012543 v08719/034521/054123;v08234/012543/012543 v0866\
    3/034521/054123;v08246/012543/012543 v08733/034521/054123;v08260/012543/012543 v08740/034521/0\
    54123;v09492/401253/123504 v09600/235410/540132;v09496/053412/045231 v09607/245301/450312;v095\
    01/310254/213054 v09586/235410/540132;v09504/512034/312450 v09560/235410/540132;v09534/043521/\
    054213 v09706/134520/504123;v09541/043521/054213 v09713/134520/504123;v09513/043521/054213 v09\
    638/134520/504123;v09548/043521/054213 v09678/134520/504123;v09553/043521/054213 v09692/235410\
    /540132;v09758/401253/123504 v10030/235410/540132;v09785/401253/123504 v10037/235410/540132;v0\
    9747/401253/123504 v09890/235410/540132;v09770/134520/504123 v09967/235410/540132;v09781/23541\
    0/540132 v09932/235410/540132;v09981/134520/504123 v10178/134520/504123;v09988/134520/504123 v\
    10185/134520/504123;v09827/134520/504123 v10084/134520/504123;v09876/134520/504123 v10124/1345\
    20/504123;v09918/134520/504123 v10150/134520/504123;v09953/134520/504123 v10164/235410/540132"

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
    ";;;;;v07091 v08570;v07064 v08582;v07084 v08589;v08239 v08719;v08274 v08761;v08239 v08670;v0827\
    9 v08775;v08284 v08782;v09496 v09607;v09492 v09600;v09504 v09593;v09496 v09567;v09541 v09713;v\
    09574 v09732;v09520 v09645;v09553 v09685;v09581 v09699;v09785 v10037;v09792 v10044;v09754 v098\
    97;v09774 v09974;v09785 v09939;v09988 v10185;v10009 v10204;v09834 v10091;v09883 v10131;v09925 \
    v10157;v09960 v10171"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v07091/201345/120345 v08570/034512/045123;v07064/201354/120354 v08582/034521/054123;v0708\
    4/201354/120354 v08589/034521/054123;v08239/012543/012543 v08719/034521/054123;v08274/012543/0\
    12543 v08761/034521/054123;v08239/034521/054123 v08670/034521/054123;v08279/012543/012543 v087\
    75/034521/054123;v08284/034521/054123 v08782/034521/054123;v09496/053412/045231 v09607/245301/\
    450312;v09492/421035/321405 v09600/245301/450312;v09504/421035/321405 v09593/235410/540132;v09\
    496/421035/321405 v09567/235410/540132;v09541/043521/054213 v09713/134520/504123;v09574/043521\
    /054213 v09732/134520/504123;v09520/043521/054213 v09645/134520/504123;v09553/134520/504123 v0\
    9685/134520/504123;v09581/043521/054213 v09699/235410/540132;v09785/401253/123504 v10037/23541\
    0/540132;v09792/134520/504123 v10044/235410/540132;v09754/134520/504123 v09897/235410/540132;v\
    09774/134520/504123 v09974/235410/540132;v09785/235410/540132 v09939/235410/540132;v09988/1345\
    20/504123 v10185/134520/504123;v10009/134520/504123 v10204/134520/504123;v09834/134520/504123 \
    v10091/134520/504123;v09883/134520/504123 v10131/134520/504123;v09925/134520/504123 v10157/134\
    520/504123;v09960/134520/504123 v10171/235410/540132"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v07044 v08630;v07057 v08636;v08253 v08747;v08284 v08789;v08260 v08698;v08301 v08852;v083\
    20 v08873;v09496 v09567;v09504 v09560;v09504 v09553;v09501 v09548;v09567 v09720;v09593 v09725;\
    v09527 v09652;v09560 v09692;v09586 v09678;v09765 v09995;v09774 v10002;v09747 v09876;v09781 v09\
    953;v09770 v09918;v09995 v10192;v10016 v10197;v09841 v10098;v09890 v10124;v09932 v10164;v0996\
    7 v10150"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v07044/201345/120345 v08630/034512/045123;v07057/201345/120345 v08636/034512/045123;v082\
    53/012543/012543 v08747/034521/054123;v08284/012543/012543 v08789/034521/054123;v08260/034521/\
    054123 v08698/034521/054123;v08301/012543/012543 v08852/034521/054123;v08320/012543/012543 v08\
    873/034521/054123;v09496/401253/123504 v09567/245301/450312;v09504/502143/132540 v09560/245301\
    /450312;v09504/310254/213054 v09553/245301/450312;v09501/502143/132540 v09548/245301/450312;v0\
    9567/043521/054213 v09720/134520/504123;v09593/043521/054213 v09725/235410/540132;v09527/13452\
    0/504123 v09652/134520/504123;v09560/134520/504123 v09692/134520/504123;v09586/134520/504123 v\
    09678/235410/540132;v09765/401253/123504 v09995/235410/540132;v09774/502143/132540 v10002/2354\
    10/540132;v09747/502143/132540 v09876/235410/540132;v09781/134520/504123 v09953/235410/540132;\
    v09770/235410/540132 v09918/235410/540132;v09995/134520/504123 v10192/134520/504123;v10016/134\
    520/504123 v10197/235410/540132;v09841/134520/504123 v10098/134520/504123;v09890/134520/50412\
    3 v10124/235410/540132;v09932/134520/504123 v10164/134520/504123;v09967/134520/504123 v10150/2\
    35410/540132"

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
    ";;;;;;;v07078 v08650;v08267 v08754;v08291 v08796;v08267 v08705;v08308 v08859;v08325 v0888\
      0;v09504 v09593;v09501 v09586;v09496 v09581;v09504 v09553;v09560 v09725;v09586 v09739;v0\
      9527 v09659;v09567 v09699;v09593 v09685;v09774 v10016;v09796 v10023;v09754 v09883;v0978\
      5 v09960;v09774 v09925;v10002 v10197;v10023 v10211;v09848 v10105;v09897 v10131;v09939 v1\
      0171;v09974 v10157"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v07078/201345/120345 v08650/034512/045123;v08267/012543/012543 v08754/034521/05412\
      3;v08291/012543/012543 v08796/034521/054123;v08267/034521/054123 v08705/034521/054123;v0\
      8308/012543/012543 v08859/034521/054123;v08325/034521/054123 v08880/034521/054123;v09504\
      /401253/123504 v09593/245301/450312;v09501/320145/231045 v09586/245301/450312;v09496/320\
      145/231045 v09581/245301/450312;v09504/320145/231045 v09553/235410/540132;v09560/043521/\
      054213 v09725/134520/504123;v09586/043521/054213 v09739/134520/504123;v09527/043521/0542\
      13 v09659/134520/504123;v09567/134520/504123 v09699/134520/504123;v09593/134520/504123 v\
      09685/235410/540132;v09774/401253/123504 v10016/235410/540132;v09796/134520/504123 v1002\
      3/235410/540132;v09754/235410/540132 v09883/235410/540132;v09785/134520/504123 v09960/23\
      5410/540132;v09774/235410/540132 v09925/235410/540132;v10002/134520/504123 v10197/134520\
      /504123;v10023/134520/504123 v10211/134520/504123;v09848/134520/504123 v10105/134520/504\
      123;v09897/134520/504123 v10131/235410/540132;v09939/134520/504123 v10171/134520/504123;\
      v09974/134520/504123 v10157/235410/540132"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08392 v08970;v08398 v08976;v08350 v08921;v08404 v08988;v08411 v08995;v09574 v09732;v0\
    9541 v09713;v09586 v09739;v09593 v09725;v09666 v10247;v09673 v10254;v09624 v10226;v09678 v1025\
    9;v09685 v10264;v10373 v10705;v10380 v10712;v10293 v10516;v10326 v10607;v10340 v10565;v10656 v\
    10891;v10663 v10898;v10446 v10766;v10502 v10811;v10551 v10844;v10593 v10858"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08392/034512/045123 v08970/034512/045123;v08398/034512/045123 v08976/034512/045123;v0\
    8350/034521/054123 v08921/034521/054123;v08404/034521/054123 v08988/034521/054123;v08411/03452\
    1/054123 v08995/034521/054123;v09574/053412/045231 v09732/154302/405321;v09541/053412/045231 v\
    09713/154302/405321;v09586/053412/045231 v09739/154302/405321;v09593/053412/045231 v09725/2453\
    01/450312;v09666/043521/054213 v10247/043521/054213;v09673/053412/045231 v10254/053412/045231;\
    v09624/043521/054213 v10226/043521/054213;v09678/043521/054213 v10259/043521/054213;v09685/043\
    521/054213 v10264/043521/054213;v10373/134520/504123 v10705/235410/540132;v10380/134520/50412\
    3 v10712/235410/540132;v10293/134520/504123 v10516/235410/540132;v10326/134520/504123 v10607/2\
    35410/540132;v10340/235410/540132 v10565/235410/540132;v10656/134520/504123 v10891/134520/5041\
    23;v10663/134520/504123 v10898/134520/504123;v10446/134520/504123 v10766/134520/504123;v10502/\
    134520/504123 v10811/134520/504123;v10551/134520/504123 v10844/134520/504123;v10593/134520/504\
    123 v10858/235410/540132"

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
    ";;;;;;;;;v08418 v09002;v08357 v08928;v08424 v09014;v08431 v09021;v09541 v09713;v09534 v09706;v\
    09560 v09725;v09567 v09720;v09673 v10254;v09666 v10247;v09631 v10233;v09692 v10264;v09699 v102\
    71;v10380 v10712;v10399 v10719;v10300 v10523;v10333 v10614;v10347 v10572;v10663 v10898;v10684 \
    v10917;v10453 v10773;v10509 v10818;v10558 v10851;v10600 v10865"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08418/034512/045123 v09002/034512/045123;v08357/034521/054123 v08928/034521/054\
      123;v08424/034521/054123 v09014/034521/054123;v08431/034521/054123 v09021/034521/054123;\
      v09541/053412/045231 v09713/154302/405321;v09534/053412/045231 v09706/154302/405321;v095\
      60/053412/045231 v09725/154302/405321;v09567/053412/045231 v09720/154302/405321;v09673/0\
      53412/045231 v10254/053412/045231;v09666/053412/045231 v10247/053412/045231;v09631/04352\
      1/054213 v10233/043521/054213;v09692/053412/045231 v10264/134520/504123;v09699/053412/04\
      5231 v10271/053412/045231;v10380/134520/504123 v10712/235410/540132;v10399/134520/50412\
      3 v10719/235410/540132;v10300/134520/504123 v10523/235410/540132;v10333/134520/504123 v1\
      0614/235410/540132;v10347/235410/540132 v10572/235410/540132;v10663/134520/504123 v10898\
      /134520/504123;v10684/134520/504123 v10917/134520/504123;v10453/134520/504123 v10773/134\
      520/504123;v10509/134520/504123 v10818/134520/504123;v10558/134520/504123 v10851/134520/\
      504123;v10600/134520/504123 v10865/235410/540132"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block157.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08344 v08915;v08378 v08956;v08385 v08963;v09520 v09645;v09513 v09638;v09527 v09659;\
    v09527 v09652;v09631 v10233;v09624 v10226;v09619 v10221;v09652 v10240;v09659 v10240;v10359 v10\
    642;v10366 v10649;v10288 v10495;v10319 v10586;v10319 v10544;v10628 v10877;v10635 v10884;v1043\
    9 v10759;v10495 v10806;v10544 v10837;v10586 v10837"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08344/034512/045123 v08915/034512/045123;v08378/034512/045123 v08956/034512/045123;\
    v08385/034512/045123 v08963/034512/045123;v09520/053412/045231 v09645/154302/405321;v09513/053\
    412/045231 v09638/154302/405321;v09527/053412/045231 v09659/154302/405321;v09527/154302/40532\
    1 v09652/154302/405321;v09631/053412/045231 v10233/053412/045231;v09624/053412/045231 v10226/0\
    53412/045231;v09619/053412/045231 v10221/053412/045231;v09652/053412/045231 v10240/053412/0452\
    31;v09659/053412/045231 v10240/154302/405321;v10359/134520/504123 v10642/235410/540132;v10366/\
    134520/504123 v10649/235410/540132;v10288/134520/504123 v10495/235410/540132;v10319/134520/504\
    123 v10586/235410/540132;v10319/235410/540132 v10544/235410/540132;v10628/134520/504123 v10877\
    /134520/504123;v10635/134520/504123 v10884/134520/504123;v10439/134520/504123 v10759/134520/50\
    4123;v10495/134520/504123 v10806/134520/504123;v10544/134520/504123 v10837/134520/504123;v1058\
    6/134520/504123 v10837/235410/540132"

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
    ";;;;;;;;;;;v08452 v09062;v08458 v09068;v09581 v09699;v09553 v09692;v09593 v09685;v09586 v\
      09678;v09699 v10271;v09685 v10264;v09659 v10240;v09725 v10264;v09739 v10259;v10387 v1067\
      0;v10392 v10677;v10293 v10502;v10340 v10593;v10326 v10551;v10670 v10905;v10691 v10910;v1\
      0460 v10780;v10516 v10811;v10565 v10858;v10607 v10844"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08452/034512/045123 v09062/034512/045123;v08458/034512/045123 v09068/034512/0\
      45123;v09581/053412/045231 v09699/245301/450312;v09553/053412/045231 v09692/245301/45031\
      2;v09593/154302/405321 v09685/245301/450312;v09586/154302/405321 v09678/245301/450312;v0\
      9699/043521/054213 v10271/043521/054213;v09685/053412/045231 v10264/053412/045231;v09659\
      /043521/054213 v10240/134520/504123;v09725/043521/054213 v10264/245301/450312;v09739/053\
      412/045231 v10259/235410/540132;v10387/134520/504123 v10670/235410/540132;v10392/235410/\
      540132 v10677/235410/540132;v10293/235410/540132 v10502/235410/540132;v10340/134520/5041\
      23 v10593/235410/540132;v10326/235410/540132 v10551/235410/540132;v10670/134520/504123 v\
      10905/134520/504123;v10691/134520/504123 v10910/235410/540132;v10460/134520/504123 v1078\
      0/134520/504123;v10516/134520/504123 v10811/235410/540132;v10565/134520/504123 v10858/13\
      4520/504123;v10607/134520/504123 v10844/235410/540132"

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

end EN.Certificate.ReplayGluingRows.Block157.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block157 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block157



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block157.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block157.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block157.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block157.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block157.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block157.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block157.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block157.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block157
end
end
