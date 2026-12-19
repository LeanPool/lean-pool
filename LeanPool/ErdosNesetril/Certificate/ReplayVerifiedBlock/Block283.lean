/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block281.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block263.Rows008From000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block183.Rows024From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block140.Rows000From000.Targets
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block283Matrix

/-! Check gluing witnesses and assemble the verified table for block 283. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock283.B0001 -/
section
/- ENReplay.Batches.GluingBlock283.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v08344 v08915;v09527 v09659;v09520 v09645;v09513 v09638;v09527 v09652;v10319 v1058\
    6;v10359 v10642;v10288 v10495;v10366 v10649;v10319 v10544;v09652 v10240;v09631 v10233;v09624 v\
    10226;v09619 v10221;v09659 v10240;v10544 v10837;v10628 v10877;v10495 v10806;v10635 v10884;v104\
    39 v10759;v10586 v10837"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v08344/430512/245103 v08915/430512/245103;v09527/350412/245031 v09659/451302/42530\
    1;v09520/350412/245031 v09645/451302/425301;v09513/350412/245031 v09638/451302/425301;v09527/4\
    51302/425301 v09652/451302/425301;v10319/431520/524103 v10586/532410/542130;v10359/431520/5241\
    03 v10642/532410/542130;v10288/431520/524103 v10495/532410/542130;v10366/431520/524103 v10649/\
    532410/542130;v10319/532410/542130 v10544/532410/542130;v09652/350412/245031 v10240/350412/245\
    031;v09631/350412/245031 v10233/350412/245031;v09624/350412/245031 v10226/350412/245031;v09619\
    /350412/245031 v10221/350412/245031;v09659/350412/245031 v10240/451302/425301;v10544/431520/52\
    4103 v10837/431520/524103;v10628/431520/524103 v10877/431520/524103;v10495/431520/524103 v1080\
    6/431520/524103;v10635/431520/524103 v10884/431520/524103;v10439/431520/524103 v10759/431520/5\
    24103;v10586/431520/524103 v10837/532410/542130"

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
    ";;;;;;;;;;;;;v07078 v08650;v07084 v08589;v07024 v08563;v07057 v08636;v09785 v09960;v09796 v100\
    23;v09774 v09925;v09774 v10016;v09754 v09883;v08325 v08880;v08291 v08796;v08267 v08754;v08267 \
    v08705;v08308 v08859;v09939 v10171;v10023 v10211;v09974 v10157;v10002 v10197;v09848 v10105;v09\
    897 v10131"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v07078/132045/302145 v08650/450312/245301;v07084/132045/302145 v08589/450312/2453\
    01;v07024/132045/302145 v08563/450312/245301;v07057/132054/302154 v08636/450321/254301;v09785/\
    451320/524301 v09960/542310/542310;v09796/451320/524301 v10023/542310/542310;v09774/542310/542\
    310 v09925/542310/542310;v09774/124053/301524 v10016/542310/542310;v09754/542310/542310 v09883\
    /542310/542310;v08325/450321/254301 v08880/450321/254301;v08291/250143/230541 v08796/450321/25\
    4301;v08267/250143/230541 v08754/450321/254301;v08267/450321/254301 v08705/450321/254301;v0830\
    8/250143/230541 v08859/450321/254301;v09939/451320/524301 v10171/451320/524301;v10023/451320/5\
    24301 v10211/451320/524301;v09974/451320/524301 v10157/542310/542310;v10002/451320/524301 v101\
    97/451320/524301;v09848/451320/524301 v10105/451320/524301;v09897/451320/524301 v10131/542310/\
    542310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v07091 v08570;v07031 v08544;v07064 v08582;v09774 v09974;v09792 v10044;v09785 v09\
    939;v09785 v10037;v09754 v09897;v08284 v08782;v08274 v08761;v08239 v08719;v08239 v08670;v0827\
    9 v08775;v09925 v10157;v10009 v10204;v09960 v10171;v09988 v10185;v09834 v10091;v09883 v10131"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v07091/132045/302145 v08570/450312/245301;v07031/132045/302145 v08544/450312/245\
    301;v07064/132054/302154 v08582/450321/254301;v09774/451320/524301 v09974/542310/542310;v09792\
    /451320/524301 v10044/542310/542310;v09785/542310/542310 v09939/542310/542310;v09785/124053/30\
    1524 v10037/542310/542310;v09754/451320/524301 v09897/542310/542310;v08284/450321/254301 v0878\
    2/450321/254301;v08274/250143/230541 v08761/450321/254301;v08239/250143/230541 v08719/450321/2\
    54301;v08239/450321/254301 v08670/450321/254301;v08279/250143/230541 v08775/450321/254301;v099\
    25/451320/524301 v10157/451320/524301;v10009/451320/524301 v10204/451320/524301;v09960/451320/\
    524301 v10171/542310/542310;v09988/451320/524301 v10185/451320/524301;v09834/451320/524301 v10\
    091/451320/524301;v09883/451320/524301 v10131/451320/524301"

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
    ";;;;;;;;;;;;;;;v07011 v08538;v07017 v08556;v09770 v09967;v09785 v10037;v09781 v09932;v09758 v1\
    0030;v09747 v09890;v08260 v08740;v08239 v08719;v08227 v08712;v08234 v08663;v08246 v08733;v0991\
    8 v10150;v09988 v10185;v09953 v10164;v09981 v10178;v09827 v10084;v09876 v10124"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v07011/132045/302145 v08538/450312/245301;v07017/132054/302154 v08556/450321/25\
    4301;v09770/451320/524301 v09967/542310/542310;v09785/124053/301524 v10037/542310/542310;v0978\
    1/542310/542310 v09932/542310/542310;v09758/124053/301524 v10030/542310/542310;v09747/124053/3\
    01524 v09890/542310/542310;v08260/250143/230541 v08740/450321/254301;v08239/250143/230541 v087\
    19/450321/254301;v08227/250143/230541 v08712/450321/254301;v08234/250143/230541 v08663/450321/\
    254301;v08246/250143/230541 v08733/450321/254301;v09918/451320/524301 v10150/451320/524301;v09\
    988/451320/524301 v10185/451320/524301;v09953/451320/524301 v10164/542310/542310;v09981/451320\
    /524301 v10178/451320/524301;v09827/451320/524301 v10084/451320/524301;v09876/451320/524301 v1\
    0124/451320/524301"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows016From000



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v07044 v08630;v09781 v09953;v09774 v10002;v09770 v09918;v09765 v09995;v09747 v\
    09876;v08320 v08873;v08284 v08789;v08253 v08747;v08260 v08698;v08301 v08852;v09932 v10164;v100\
    16 v10197;v09967 v10150;v09995 v10192;v09841 v10098;v09890 v10124"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;v07044/132045/302145 v08630/450312/245301;v09781/451320/524301 v09953/542310/5\
    42310;v09774/215043/310542 v10002/542310/542310;v09770/542310/542310 v09918/542310/542310;v097\
    65/124053/301524 v09995/542310/542310;v09747/215043/310542 v09876/542310/542310;v08320/250143/\
    230541 v08873/450321/254301;v08284/250143/230541 v08789/450321/254301;v08253/250143/230541 v08\
    747/450321/254301;v08260/450321/254301 v08698/450321/254301;v08301/250143/230541 v08852/450321\
    /254301;v09932/451320/524301 v10164/451320/524301;v10016/451320/524301 v10197/542310/542310;v0\
    9967/451320/524301 v10150/542310/542310;v09995/451320/524301 v10192/451320/524301;v09841/45132\
    0/524301 v10098/451320/524301;v09890/451320/524301 v10124/542310/542310"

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
    ";;;;;;;;;;;;;;;;;v10962 v11053;v10967 v11058;v10949 v11026;v10967 v11058;v10949 v11026;v10347 \
    v10600;v10333 v10614;v10326 v10607;v10319 v10586;v10340 v10593;v11183 v11408;v11236 v11461;v11\
    149 v11374;v11236 v11461;v11102 v11327;v11149 v11374"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;v10962/532401/452130 v11053/532401/452130;v10967/205134/130452 v11058/532401/\
    452130;v10949/532410/542130 v11026/532410/542130;v10967/215034/310452 v11058/542301/452310;v10\
    949/542310/542310 v11026/542310/542310;v10347/451302/425301 v10600/542301/452310;v10333/451302\
    /425301 v10614/542301/452310;v10326/451302/425301 v10607/542301/452310;v10319/451302/425301 v1\
    0586/542301/452310;v10340/451302/425301 v10593/542301/452310;v11183/532410/542130 v11408/53241\
    0/542130;v11236/532410/542130 v11461/532410/542130;v11149/532410/542130 v11374/532410/542130;v\
    11236/542310/542310 v11461/542310/542310;v11102/532410/542130 v11327/532410/542130;v11149/5423\
    10/542310 v11374/542310/542310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows016From000



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10962 v11071;v10949 v11040;v10406 v10698;v1039\
    9 v10719;v10380 v10712;v10366 v10649;v10392 v10677;v11189 v11414;v11243 v11468;v11156 v11381;v\
    11250 v11475;v11108 v11333;v11163 v11388"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;v10956/205134/130452 v11065/532401/452130;v10939/205143/130542 v11033/532410\
    /542130;v10962/205134/130452 v11071/532401/452130;v10949/215043/310542 v11040/542310/542310;v1\
    0406/451302/425301 v10698/542301/452310;v10399/451302/425301 v10719/542301/452310;v10380/45130\
    2/425301 v10712/542301/452310;v10366/451302/425301 v10649/542301/452310;v10392/542301/452310 v\
    10677/542301/452310;v11189/532410/542130 v11414/532410/542130;v11243/532410/542130 v11468/5324\
    10/542130;v11156/532410/542130 v11381/532410/542130;v11250/532410/542130 v11475/532410/542130;\
    v11108/532410/542130 v11333/532410/542130;v11163/542310/542310 v11388/542310/542310"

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
    ";;;;;;;;;;;;;;;;;;;v10933 v11015;v10949 v11040;v10946 v11021;v10333 v10558;v10347 v10572;v1034\
    0 v10565;v10319 v10544;v10326 v10551;v11176 v11401;v11216 v11441;v11135 v11360;v11223 v11448;v\
    11095 v11320;v11142 v11367"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;v10933/205134/130452 v11015/532401/452130;v10949/205134/130452 v11040/\
      532401/452130;v10946/205134/130452 v11021/532401/452130;v10333/542301/452310 v10558/5423\
      01/452310;v10347/542301/452310 v10572/542301/452310;v10340/542301/452310 v10565/542301/4\
      52310;v10319/542301/452310 v10544/542301/452310;v10326/542301/452310 v10551/542301/45231\
      0;v11176/532410/542130 v11401/532410/542130;v11216/532410/542130 v11441/532410/542130;v1\
      1135/532410/542130 v11360/532410/542130;v11223/532410/542130 v11448/532410/542130;v11095\
      /532410/542130 v11320/532410/542130;v11142/542310/542310 v11367/542310/542310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows016From000



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v10956 v11065;v10939 v11033;v10392 v10691;v10380 v10712;v10373 v10705;v103\
    59 v10642;v10387 v10670;v11189 v11414;v11250 v11475;v11163 v11388;v11243 v11468;v11108 v11333;\
    v11156 v11381"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;v10956/215034/310452 v11065/542301/452310;v10939/215043/310542 v11033/5423\
    10/542310;v10392/451302/425301 v10691/542301/452310;v10380/451302/425301 v10712/542301/452310;\
    v10373/451302/425301 v10705/542301/452310;v10359/451302/425301 v10642/542301/452310;v10387/451\
    302/425301 v10670/542301/452310;v11189/542310/542310 v11414/542310/542310;v11250/532410/54213\
    0 v11475/532410/542130;v11163/532410/542130 v11388/532410/542130;v11243/542310/542310 v11468/5\
    42310/542310;v11108/542310/542310 v11333/542310/542310;v11156/542310/542310 v11381/542310/5423\
    10"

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
    ";;;;;;;;;;;;;;;;;;;;;v10933 v11015;v10300 v10509;v10300 v10523;v10293 v10516;v10288 v10495;v10\
    293 v10502;v11176 v11401;v11223 v11448;v11142 v11367;v11216 v11441;v11095 v11320;v11135 v11360"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;v10933/215034/310452 v11015/542301/452310;v10300/542301/452310 v1050\
      9/542301/452310;v10300/451302/425301 v10523/542301/452310;v10293/451302/425301 v10516/54\
      2301/452310;v10288/451302/425301 v10495/542301/452310;v10293/542301/452310 v10502/542301\
      /452310;v11176/542310/542310 v11401/542310/542310;v11223/542310/542310 v11448/542310/542\
      310;v11142/532410/542130 v11367/532410/542130;v11216/542310/542310 v11441/542310/542310;\
      v11095/542310/542310 v11320/542310/542310;v11135/542310/542310 v11360/542310/542310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows016From000



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v08472 v09082;v08431 v09021;v08411 v08995;v08385 v08963;v08458 v09068;v1\
    0572 v10865;v10698 v10924;v10614 v10851;v10677 v10910;v10467 v10787;v10523 v10818"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;v08472/450312/245301 v09082/450312/245301;v08431/450312/245301 v09021/45\
    0312/245301;v08411/450312/245301 v08995/450312/245301;v08385/450321/254301 v08963/450321/25430\
    1;v08458/450321/254301 v09068/450321/254301;v10572/451320/524301 v10865/451320/524301;v10698/4\
    51320/524301 v10924/451320/524301;v10614/451320/524301 v10851/542310/542310;v10677/451320/5243\
    01 v10910/451320/524301;v10467/451320/524301 v10787/451320/524301;v10523/451320/524301 v10818/\
    542310/542310"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v08418 v09002;v08398 v08976;v08357 v08928;v08424 v09014;v10558 v10851;v\
    10684 v10917;v10600 v10865;v10663 v10898;v10453 v10773;v10509 v10818"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;v08418/450312/245301 v09002/450312/245301;v08398/450312/245301 v08976/4\
    50312/245301;v08357/450321/254301 v08928/450321/254301;v08424/450321/254301 v09014/450321/2543\
    01;v10558/451320/524301 v10851/451320/524301;v10684/451320/524301 v10917/451320/524301;v10600/\
    451320/524301 v10865/542310/542310;v10663/451320/524301 v10898/451320/524301;v10453/451320/524\
    301 v10773/451320/524301;v10509/451320/524301 v10818/451320/524301"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock283.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows024From000



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392 v08970;v08350 v08921;v08404 v08988;v10551 v10844;v10663 v10898;\
    v10593 v10858;v10656 v10891;v10446 v10766;v10502 v10811"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;v08392/450312/245301 v08970/450312/245301;v08350/450321/254301 v08921/\
    450321/254301;v08404/450321/254301 v08988/450321/254301;v10551/451320/524301 v10844/451320/524\
    301;v10663/451320/524301 v10898/451320/524301;v10593/451320/524301 v10858/542310/542310;v10656\
    /451320/524301 v10891/451320/524301;v10446/451320/524301 v10766/451320/524301;v10502/451320/52\
    4301 v10811/451320/524301"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344 v08915;v08378 v08956;v10544 v10837;v10635 v10884;v10586 v\
      10837;v10628 v10877;v10439 v10759;v10495 v10806"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v08344/450312/245301 v08915/450312/245301;v08378/450312/245301 v08956\
    /450312/245301;v10544/451320/524301 v10837/451320/524301;v10635/451320/524301 v10884/451320/52\
    4301;v10586/451320/524301 v10837/542310/542310;v10628/451320/524301 v10877/451320/524301;v1043\
    9/451320/524301 v10759/451320/524301;v10495/451320/524301 v10806/451320/524301"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows024From000



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452 v09062;v10565 v10858;v10691 v10910;v10607 v10844;v10670 v1090\
    5;v10460 v10780;v10516 v10811"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v08452/450312/245301 v09062/450312/245301;v10565/451320/524301 v1085\
    8/451320/524301;v10691/451320/524301 v10910/542310/542310;v10607/451320/524301 v10844/542310/5\
    42310;v10670/451320/524301 v10905/451320/524301;v10460/451320/524301 v10780/451320/524301;v105\
    16/451320/524301 v10811/542310/542310"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583 v11738;v11588 v11743;v11556 v11711;v11588 v11743;v11512 v116\
    67;v11556 v11711"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v11583/532401/452130 v11738/532401/452130;v11588/532401/452130 v117\
    43/532401/452130;v11556/532410/542130 v11711/532410/542130;v11588/542301/452310 v11743/542301/\
    452310;v11512/532410/542130 v11667/532410/542130;v11556/542310/542310 v11711/542310/542310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows024From000



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11563 v11718;v11601 v11756;v11518 v11673;v11570 v11\
    725"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/532401/452130 v11750/532401/452130;v11563/532410/542130 v11\
    718/532410/542130;v11601/532401/452130 v11756/532401/452130;v11518/532410/542130 v11673/532410\
    /542130;v11570/542310/542310 v11725/542310/542310"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700;v11570 v11725;v11505 v11660;v11551 v11706"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/532401/452130 v11700/532401/452130;v11570/532401/452130 v1\
    1725/532401/452130;v11505/532410/542130 v11660/532410/542130;v11551/532401/452130 v11706/53240\
    1/452130"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows024From000



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595 v11750;v11518 v11673;v11563 v11718"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11595/542301/452310 v11750/542301/452310;v11518/542310/542310 v\
    11673/542310/542310;v11563/542310/542310 v11718/542310/542310"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500 v11655;v11505 v11660"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11500/532401/452130 v11655/532401/452130;v11505/542301/452310 \
    v11660/542301/452310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows032From000



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545 v11700"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v11545/542301/452310 v11700/542301/452310"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows032From000
end
end
end
end

/- ENReplay.Batches.GluingBlock283.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v07078 v08650;v07024 v08563;v07057 v08636;v07084 v08589;v05471 v06375;v05428 v06277;v05454 v06\
    312;v05428 v06235;v08325 v08880;v08267 v08754;v08308 v08859;v08291 v08796;v08267 v08705;v0949\
    6 v09581;v09504 v09593;v09501 v09586;v09504 v09553;v09785 v09960;v09774 v10016;v09754 v09883;v\
    09796 v10023;v09774 v09925;v09567 v09699;v09560 v09725;v09586 v09739;v09527 v09659;v09593 v096\
    85;v09939 v10171;v10002 v10197;v09897 v10131;v10023 v10211;v09848 v10105;v09974 v10157"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v07078/102345/102345 v08650/430512/245103;v07024/102345/102345 v08563/430512/245103;v07057/102\
    354/102354 v08636/430521/254103;v07084/102345/102345 v08589/430512/245103;v05471/130524/20415\
    3 v06375/340512/245013;v05428/130524/204153 v06277/340512/245013;v05454/240513/240513 v06312/3\
    40512/245013;v05428/240513/240513 v06235/340512/245013;v08325/430521/254103 v08880/430521/2541\
    03;v08267/210543/210543 v08754/430521/254103;v08308/210543/210543 v08859/430521/254103;v08291/\
    210543/210543 v08796/430521/254103;v08267/430521/254103 v08705/430521/254103;v09496/023145/031\
    245 v09581/542301/452310;v09504/104253/103524 v09593/542301/452310;v09501/023145/031245 v09586\
    /542301/452310;v09504/023145/031245 v09553/532410/542130;v09785/431520/524103 v09960/532410/54\
    2130;v09774/104253/103524 v10016/532410/542130;v09754/532410/542130 v09883/532410/542130;v0979\
    6/431520/524103 v10023/532410/542130;v09774/532410/542130 v09925/532410/542130;v09567/431520/5\
    24103 v09699/431520/524103;v09560/340521/254013 v09725/431520/524103;v09586/340521/254013 v097\
    39/431520/524103;v09527/340521/254013 v09659/431520/524103;v09593/431520/524103 v09685/532410/\
    542130;v09939/431520/524103 v10171/431520/524103;v10002/431520/524103 v10197/431520/524103;v09\
    897/431520/524103 v10131/532410/542130;v10023/431520/524103 v10211/431520/524103;v09848/431520\
    /524103 v10105/431520/524103;v09974/431520/524103 v10157/532410/542130"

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
    ";v07011 v08538;v07017 v08556;v07031 v08544;v05435 v06291;v05409 v06256;v05421 v06263;v05416 v0\
    6214;v08260 v08740;v08227 v08712;v08246 v08733;v08239 v08719;v08234 v08663;v09501 v09586;v0949\
    2 v09600;v09496 v09607;v09504 v09560;v09770 v09967;v09758 v10030;v09747 v09890;v09785 v10037;v\
    09781 v09932;v09548 v09678;v09534 v09706;v09541 v09713;v09513 v09638;v09553 v09692;v09918 v101\
    50;v09981 v10178;v09876 v10124;v09988 v10185;v09827 v10084;v09953 v10164"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v07011/102345/102345 v08538/430512/245103;v07017/102354/102354 v08556/430521/254103;v07031/10\
    2345/102345 v08544/430512/245103;v05435/130524/204153 v06291/340512/245013;v05409/130524/20415\
    3 v06256/340512/245013;v05421/130524/204153 v06263/340512/245013;v05416/240513/240513 v06214/3\
    40512/245013;v08260/210543/210543 v08740/430521/254103;v08227/210543/210543 v08712/430521/2541\
    03;v08246/210543/210543 v08733/430521/254103;v08239/210543/210543 v08719/430521/254103;v08234/\
    210543/210543 v08663/430521/254103;v09501/013254/013254 v09586/532410/542130;v09492/104253/103\
    524 v09600/532410/542130;v09496/350412/245031 v09607/542301/452310;v09504/215034/310452 v09560\
    /532410/542130;v09770/431520/524103 v09967/532410/542130;v09758/104253/103524 v10030/532410/54\
    2130;v09747/104253/103524 v09890/532410/542130;v09785/104253/103524 v10037/532410/542130;v0978\
    1/532410/542130 v09932/532410/542130;v09548/340521/254013 v09678/431520/524103;v09534/340521/2\
    54013 v09706/431520/524103;v09541/340521/254013 v09713/431520/524103;v09513/340521/254013 v096\
    38/431520/524103;v09553/340521/254013 v09692/532410/542130;v09918/431520/524103 v10150/431520/\
    524103;v09981/431520/524103 v10178/431520/524103;v09876/431520/524103 v10124/431520/524103;v09\
    988/431520/524103 v10185/431520/524103;v09827/431520/524103 v10084/431520/524103;v09953/431520\
    /524103 v10164/532410/542130"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v07044 v08630;v07064 v08582;v05485 v06389;v05442 v06284;v05459 v06319;v05435 v06242;v08320 v\
    08873;v08253 v08747;v08301 v08852;v08284 v08789;v08260 v08698;v09504 v09553;v09496 v09567;v095\
    04 v09560;v09501 v09548;v09781 v09953;v09765 v09995;v09747 v09876;v09774 v10002;v09770 v09918;\
    v09560 v09692;v09567 v09720;v09593 v09725;v09527 v09652;v09586 v09678;v09932 v10164;v09995 v10\
    192;v09890 v10124;v10016 v10197;v09841 v10098;v09967 v10150"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v07044/102345/102345 v08630/430512/245103;v07064/102345/102345 v08582/430512/245103;v05485/2\
    40513/240513 v06389/340512/245013;v05442/130524/204153 v06284/340512/245013;v05459/240513/2405\
    13 v06319/340512/245013;v05435/240513/240513 v06242/340512/245013;v08320/210543/210543 v08873/\
    430521/254103;v08253/210543/210543 v08747/430521/254103;v08301/210543/210543 v08852/430521/254\
    103;v08284/210543/210543 v08789/430521/254103;v08260/430521/254103 v08698/430521/254103;v09504\
    /013254/013254 v09553/542301/452310;v09496/104253/103524 v09567/542301/452310;v09504/205143/13\
    0542 v09560/542301/452310;v09501/205143/130542 v09548/542301/452310;v09781/431520/524103 v0995\
    3/532410/542130;v09765/104253/103524 v09995/532410/542130;v09747/205143/130542 v09876/532410/5\
    42130;v09774/205143/130542 v10002/532410/542130;v09770/532410/542130 v09918/532410/542130;v095\
    60/431520/524103 v09692/431520/524103;v09567/340521/254013 v09720/431520/524103;v09593/340521/\
    254013 v09725/532410/542130;v09527/431520/524103 v09652/431520/524103;v09586/431520/524103 v09\
    678/532410/542130;v09932/431520/524103 v10164/431520/524103;v09995/431520/524103 v10192/431520\
    /524103;v09890/431520/524103 v10124/532410/542130;v10016/431520/524103 v10197/532410/542130;v0\
    9841/431520/524103 v10098/431520/524103;v09967/431520/524103 v10150/532410/542130"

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
    ";;;v07091 v08570;v05459 v06326;v05421 v06263;v05449 v06298;v05421 v06221;v08284 v08782;v0\
      8239 v08719;v08279 v08775;v08274 v08761;v08239 v08670;v09504 v09593;v09496 v09607;v0949\
      2 v09600;v09496 v09567;v09774 v09974;v09785 v10037;v09754 v09897;v09792 v10044;v09785 v0\
      9939;v09553 v09685;v09541 v09713;v09574 v09732;v09520 v09645;v09581 v09699;v09925 v10157\
      \x3bv09988 v10185;v09883 v10131;v10009 v10204;v09834 v10091;v09960 v10171"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v07091/102345/102345 v08570/430512/245103;v05459/130524/204153 v06326/340512/245013;v05421/\
    130524/204153 v06263/340512/245013;v05449/240513/240513 v06298/340512/245013;v05421/240513/240\
    513 v06221/340512/245013;v08284/430521/254103 v08782/430521/254103;v08239/210543/210543 v08719\
    /430521/254103;v08279/210543/210543 v08775/430521/254103;v08274/210543/210543 v08761/430521/25\
    4103;v08239/430521/254103 v08670/430521/254103;v09504/124035/301425 v09593/532410/542130;v0949\
    6/350412/245031 v09607/542301/452310;v09492/124035/301425 v09600/542301/452310;v09496/124035/3\
    01425 v09567/532410/542130;v09774/431520/524103 v09974/532410/542130;v09785/104253/103524 v100\
    37/532410/542130;v09754/431520/524103 v09897/532410/542130;v09792/431520/524103 v10044/532410/\
    542130;v09785/532410/542130 v09939/532410/542130;v09553/431520/524103 v09685/431520/524103;v09\
    541/340521/254013 v09713/431520/524103;v09574/340521/254013 v09732/431520/524103;v09520/340521\
    /254013 v09645/431520/524103;v09581/340521/254013 v09699/532410/542130;v09925/431520/524103 v1\
    0157/431520/524103;v09988/431520/524103 v10185/431520/524103;v09883/431520/524103 v10131/43152\
    0/524103;v10009/431520/524103 v10204/431520/524103;v09834/431520/524103 v10091/431520/524103;v\
    09960/431520/524103 v10171/532410/542130"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v04122 v04637;v04109 v04613;v04109 v04613;v04092 v04590;v05658 v06627;v05609 v06543;v0567\
    2 v06641;v05637 v06578;v05532 v06452;v05471 v06375;v05459 v06326;v05435 v06291;v05485 v06389;v\
    07588 v07775;v07616 v07854;v07616 v07815;v07616 v07854;v07616 v07815;v05658 v06627;v05637 v065\
    78;v05609 v06543;v05532 v06452;v05672 v06641;v07672 v07975;v07700 v08054;v07700 v08015;v07700 \
    v08054;v07644 v07905;v07700 v08015"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v04122/140523/204513 v04637/340512/245013;v04109/140523/204513 v04613/340512/245013;v04109\
    /150423/204531 v04613/350412/245031;v04092/140532/205413 v04590/340521/254013;v05658/240531/25\
    0413 v06627/340521/254013;v05609/240531/250413 v06543/340521/254013;v05672/240531/250413 v0664\
    1/340521/254013;v05637/240531/250413 v06578/340521/254013;v05532/240531/250413 v06452/340521/2\
    54013;v05471/150342/205341 v06375/350421/254031;v05459/150342/205341 v06326/350421/254031;v054\
    35/150342/205341 v06291/350421/254031;v05485/150342/205341 v06389/350421/254031;v07588/341520/\
    524013 v07775/341520/524013;v07616/240531/250413 v07854/341520/524013;v07616/341520/524013 v07\
    815/341520/524013;v07616/250431/250431 v07854/351420/524031;v07616/351420/524031 v07815/351420\
    /524031;v05658/250431/250431 v06627/350421/254031;v05637/250431/250431 v06578/350421/254031;v0\
    5609/250431/250431 v06543/350421/254031;v05532/250431/250431 v06452/350421/254031;v05672/25043\
    1/250431 v06641/350421/254031;v07672/341520/524013 v07975/341520/524013;v07700/240531/250413 v\
    08054/341520/524013;v07700/341520/524013 v08015/341520/524013;v07700/250431/250431 v08054/3514\
    20/524031;v07644/240531/250413 v07905/341520/524013;v07700/351420/524031 v08015/351420/524031"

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
    ";;;;;v04098 v04596;v04104 v04602;v04079 v04571;v05595 v06529;v05581 v06508;v05602 v06536;v0558\
    8 v06515;v05504 v06417;v05454 v06312;v05449 v06298;v05421 v06263;v05459 v06319;v07581 v07768;v\
    07594 v07841;v07607 v07801;v07601 v07848;v07612 v07808;v05623 v06564;v05616 v06550;v05588 v065\
    15;v05511 v06424;v05630 v06571;v07665 v07968;v07678 v08041;v07691 v08001;v07685 v08048;v07637 \
    v07898;v07696 v08008"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v04098/140523/204513 v04596/340512/245013;v04104/140523/204513 v04602/340512/245013;v0407\
    9/140532/205413 v04571/340521/254013;v05595/240531/250413 v06529/340521/254013;v05581/240531/2\
    50413 v06508/340521/254013;v05602/240531/250413 v06536/340521/254013;v05588/240531/250413 v065\
    15/340521/254013;v05504/240531/250413 v06417/340521/254013;v05454/150342/205341 v06312/350421/\
    254031;v05449/150342/205341 v06298/350421/254031;v05421/150342/205341 v06263/350421/254031;v05\
    459/250431/250431 v06319/350421/254031;v07581/341520/524013 v07768/341520/524013;v07594/240531\
    /250413 v07841/341520/524013;v07607/240531/250413 v07801/341520/524013;v07601/240531/250413 v0\
    7848/341520/524013;v07612/240531/250413 v07808/351420/524031;v05623/250431/250431 v06564/35042\
    1/254031;v05616/250431/250431 v06550/350421/254031;v05588/250431/250431 v06515/350421/254031;v\
    05511/250431/250431 v06424/350421/254031;v05630/250431/250431 v06571/350421/254031;v07665/3415\
    20/524013 v07968/341520/524013;v07678/240531/250413 v08041/341520/524013;v07691/240531/250413 \
    v08001/341520/524013;v07685/240531/250413 v08048/341520/524013;v07637/240531/250413 v07898/341\
    520/524013;v07696/240531/250413 v08008/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v04098 v04596;v04079 v04571;v05623 v06564;v05588 v06515;v05630 v06571;v05616 v06550;v055\
    11 v06424;v05428 v06277;v05421 v06263;v05409 v06256;v05442 v06284;v07581 v07768;v07601 v07848;\
    v07612 v07808;v07594 v07841;v07607 v07801;v05595 v06529;v05588 v06515;v05581 v06508;v05504 v06\
    417;v05602 v06536;v07665 v07968;v07685 v08048;v07696 v08008;v07678 v08041;v07637 v07898;v0769\
    1 v08001"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v04098/150423/204531 v04596/350412/245031;v04079/150432/205431 v04571/350421/254031;v056\
    23/240531/250413 v06564/340521/254013;v05588/240531/250413 v06515/340521/254013;v05630/240531/\
    250413 v06571/340521/254013;v05616/240531/250413 v06550/340521/254013;v05511/240531/250413 v06\
    424/340521/254013;v05428/150342/205341 v06277/350421/254031;v05421/150342/205341 v06263/350421\
    /254031;v05409/150342/205341 v06256/350421/254031;v05442/150342/205341 v06284/350421/254031;v0\
    7581/351420/524031 v07768/351420/524031;v07601/240531/250413 v07848/341520/524013;v07612/25043\
    1/250431 v07808/341520/524013;v07594/250431/250431 v07841/351420/524031;v07607/250431/250431 v\
    07801/351420/524031;v05595/250431/250431 v06529/350421/254031;v05588/250431/250431 v06515/3504\
    21/254031;v05581/250431/250431 v06508/350421/254031;v05504/250431/250431 v06417/350421/254031;\
    v05602/250431/250431 v06536/350421/254031;v07665/351420/524031 v07968/351420/524031;v07685/240\
    531/250413 v08048/341520/524013;v07696/250431/250431 v08008/341520/524013;v07678/250431/25043\
    1 v08041/351420/524031;v07637/250431/250431 v07898/351420/524031;v07691/250431/250431 v08001/3\
    51420/524031"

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
    ";;;;;;;v04074 v04566;v05560 v06487;v05546 v06466;v05567 v06494;v05553 v06473;v05497 v0641\
      0;v05428 v06235;v05421 v06221;v05416 v06214;v05435 v06242;v07577 v07762;v07570 v07828;v0\
      7581 v07794;v07570 v07828;v07581 v07794;v05560 v06487;v05553 v06473;v05546 v06466;v0549\
      7 v06410;v05567 v06494;v07661 v07962;v07654 v08028;v07665 v07994;v07654 v08028;v07631 v0\
      7892;v07665 v07994"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v04074/140523/204513 v04566/340512/245013;v05560/240531/250413 v06487/340521/25401\
      3;v05546/240531/250413 v06466/340521/254013;v05567/240531/250413 v06494/340521/254013;v0\
      5553/240531/250413 v06473/340521/254013;v05497/240531/250413 v06410/340521/254013;v05428\
      /250431/250431 v06235/350421/254031;v05421/250431/250431 v06221/350421/254031;v05416/150\
      342/205341 v06214/350421/254031;v05435/250431/250431 v06242/350421/254031;v07577/240531/\
      250413 v07762/341520/524013;v07570/240531/250413 v07828/341520/524013;v07581/240531/2504\
      13 v07794/341520/524013;v07570/250431/250431 v07828/351420/524031;v07581/250431/250431 v\
      07794/351420/524031;v05560/250431/250431 v06487/350421/254031;v05553/250431/250431 v0647\
      3/350421/254031;v05546/250431/250431 v06466/350421/254031;v05497/250431/250431 v06410/35\
      0421/254031;v05567/250431/250431 v06494/350421/254031;v07661/240531/250413 v07962/341520\
      /524013;v07654/240531/250413 v08028/341520/524013;v07665/240531/250413 v07994/341520/524\
      013;v07654/250431/250431 v08028/351420/524031;v07631/240531/250413 v07892/341520/524013;\
      v07665/250431/250431 v07994/351420/524031"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v08472 v09082;v08411 v08995;v08458 v09068;v08431 v09021;v08385 v08963;v09567 v09699;v0\
    9553 v09685;v09548 v09678;v09560 v09692;v10347 v10600;v10392 v10691;v10300 v10509;v10406 v1069\
    8;v10333 v10558;v09720 v10271;v09692 v10264;v09678 v10259;v09652 v10240;v09725 v10264;v10572 v\
    10865;v10677 v10910;v10523 v10818;v10698 v10924;v10467 v10787;v10614 v10851"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v08472/430512/245103 v09082/430512/245103;v08411/430512/245103 v08995/430512/245103;v0\
    8458/430521/254103 v09068/430521/254103;v08431/430512/245103 v09021/430512/245103;v08385/43052\
    1/254103 v08963/430521/254103;v09567/451302/425301 v09699/451302/425301;v09553/451302/425301 v\
    09685/451302/425301;v09548/350412/245031 v09678/451302/425301;v09560/451302/425301 v09692/4513\
    02/425301;v10347/431520/524103 v10600/532410/542130;v10392/431520/524103 v10691/532410/542130;\
    v10300/532410/542130 v10509/532410/542130;v10406/431520/524103 v10698/532410/542130;v10333/532\
    410/542130 v10558/532410/542130;v09720/350412/245031 v10271/451302/425301;v09692/340521/25401\
    3 v10264/451302/425301;v09678/350412/245031 v10259/350412/245031;v09652/340521/254013 v10240/3\
    40521/254013;v09725/350412/245031 v10264/532410/542130;v10572/431520/524103 v10865/431520/5241\
    03;v10677/431520/524103 v10910/431520/524103;v10523/431520/524103 v10818/532410/542130;v10698/\
    431520/524103 v10924/431520/524103;v10467/431520/524103 v10787/431520/524103;v10614/431520/524\
    103 v10851/532410/542130"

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
    ";;;;;;;;;v08392 v08970;v08404 v08988;v08398 v08976;v08350 v08921;v09586 v09739;v09574 v09732;v\
    09541 v09713;v09593 v09725;v10326 v10607;v10373 v10705;v10293 v10516;v10380 v10712;v10340 v105\
    65;v09678 v10259;v09666 v10247;v09673 v10254;v09624 v10226;v09685 v10264;v10551 v10844;v10656 \
    v10891;v10502 v10811;v10663 v10898;v10446 v10766;v10593 v10858"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v08392/430512/245103 v08970/430512/245103;v08404/430521/254103 v08988/430521/254\
      103;v08398/430512/245103 v08976/430512/245103;v08350/430521/254103 v08921/430521/254103;\
      v09586/350412/245031 v09739/451302/425301;v09574/350412/245031 v09732/451302/425301;v095\
      41/350412/245031 v09713/451302/425301;v09593/350412/245031 v09725/542301/452310;v10326/4\
      31520/524103 v10607/532410/542130;v10373/431520/524103 v10705/532410/542130;v10293/43152\
      0/524103 v10516/532410/542130;v10380/431520/524103 v10712/532410/542130;v10340/532410/54\
      2130 v10565/532410/542130;v09678/340521/254013 v10259/340521/254013;v09666/340521/25401\
      3 v10247/340521/254013;v09673/350412/245031 v10254/350412/245031;v09624/340521/254013 v1\
      0226/340521/254013;v09685/340521/254013 v10264/340521/254013;v10551/431520/524103 v10844\
      /431520/524103;v10656/431520/524103 v10891/431520/524103;v10502/431520/524103 v10811/431\
      520/524103;v10663/431520/524103 v10898/431520/524103;v10446/431520/524103 v10766/431520/\
      524103;v10593/431520/524103 v10858/532410/542130"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block283.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v08452 v09062;v08424 v09014;v08378 v08956;v09593 v09685;v09581 v09699;v09553 v09692;\
    v09586 v09678;v10340 v10593;v10387 v10670;v10293 v10502;v10392 v10677;v10326 v10551;v09725 v10\
    264;v09699 v10271;v09685 v10264;v09659 v10240;v09739 v10259;v10565 v10858;v10670 v10905;v1051\
    6 v10811;v10691 v10910;v10460 v10780;v10607 v10844"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v08452/430512/245103 v09062/430512/245103;v08424/430512/245103 v09014/430512/245103;\
    v08378/430521/254103 v08956/430521/254103;v09593/451302/425301 v09685/542301/452310;v09581/350\
    412/245031 v09699/542301/452310;v09553/350412/245031 v09692/542301/452310;v09586/451302/42530\
    1 v09678/542301/452310;v10340/431520/524103 v10593/532410/542130;v10387/431520/524103 v10670/5\
    32410/542130;v10293/532410/542130 v10502/532410/542130;v10392/532410/542130 v10677/532410/5421\
    30;v10326/532410/542130 v10551/532410/542130;v09725/340521/254013 v10264/542301/452310;v09699/\
    340521/254013 v10271/340521/254013;v09685/350412/245031 v10264/350412/245031;v09659/340521/254\
    013 v10240/431520/524103;v09739/350412/245031 v10259/532410/542130;v10565/431520/524103 v10858\
    /431520/524103;v10670/431520/524103 v10905/431520/524103;v10516/431520/524103 v10811/532410/54\
    2130;v10691/431520/524103 v10910/532410/542130;v10460/431520/524103 v10780/431520/524103;v1060\
    7/431520/524103 v10844/532410/542130"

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
    ";;;;;;;;;;;v08418 v09002;v08357 v08928;v09560 v09725;v09541 v09713;v09534 v09706;v09567 v\
      09720;v10333 v10614;v10380 v10712;v10300 v10523;v10399 v10719;v10347 v10572;v09692 v1026\
      4;v09673 v10254;v09666 v10247;v09631 v10233;v09699 v10271;v10558 v10851;v10663 v10898;v1\
      0509 v10818;v10684 v10917;v10453 v10773;v10600 v10865"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v08418/430512/245103 v09002/430512/245103;v08357/430521/254103 v08928/430521/2\
      54103;v09560/350412/245031 v09725/451302/425301;v09541/350412/245031 v09713/451302/42530\
      1;v09534/350412/245031 v09706/451302/425301;v09567/350412/245031 v09720/451302/425301;v1\
      0333/431520/524103 v10614/532410/542130;v10380/431520/524103 v10712/532410/542130;v10300\
      /431520/524103 v10523/532410/542130;v10399/431520/524103 v10719/532410/542130;v10347/532\
      410/542130 v10572/532410/542130;v09692/350412/245031 v10264/431520/524103;v09673/350412/\
      245031 v10254/350412/245031;v09666/350412/245031 v10247/350412/245031;v09631/340521/2540\
      13 v10233/340521/254013;v09699/350412/245031 v10271/350412/245031;v10558/431520/524103 v\
      10851/431520/524103;v10663/431520/524103 v10898/431520/524103;v10509/431520/524103 v1081\
      8/431520/524103;v10684/431520/524103 v10917/431520/524103;v10453/431520/524103 v10773/43\
      1520/524103;v10600/431520/524103 v10865/532410/542130"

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

end EN.Certificate.ReplayGluingRows.Block283.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block283 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block283



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block283.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block283.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block283.Rows032From000.Row032From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block283.Rows032From000.Row032From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block283.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block283.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block283.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block283.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block283
end
end
